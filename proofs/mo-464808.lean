import OMAStatements.S_mo_464808

-- Problem: Relations in a certain Lie algebra
-- Upstream: formal-conjectures statements/mo-464808.lean:0 (OMA.S_mo_464808.main)
-- Credit: @apullin

/-!
Ma, The relations of a Lie subalgebra considered by Tao: a complete presentation,
Hexagon 2611.00542v1, https://hexagonmath.org/2611.00542v1, section 7,
gives the quadratic reduction rules. We interchange D and E in those rules and
order all D letters above all E letters. A symmetric bracket indexed by
i ≤ j ≤ ... then has leading word D_i E_j ... . These words concatenate without
new reductions and can be decoded by splitting at every D. This gives a direct
proof of injectivity without dimension counting or polarization.
-/

namespace OMA.MO464808

local instance (priority := 100) associativeLieRing (A : Type*) [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

/-! The free Lie algebra embeds into the free associative algebra. -/

noncomputable section

theorem free_induction {X : Type*} (p : FreeLieAlgebra ℝ X → Prop)
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (r : ℝ) x, p x → p (r • x))
    (hb : ∀ x y, p x → p y → p ⁅x, y⁆)
    (hg : ∀ i, p (FreeLieAlgebra.of ℝ i)) (x : FreeLieAlgebra ℝ X) : p x := by
  let K : LieSubalgebra ℝ (FreeLieAlgebra ℝ X) :=
    { carrier := {x | p x}
      zero_mem' := hz
      add_mem' := fun hx hy => ha _ _ hx hy
      smul_mem' := fun r _ hx => hs r _ hx
      lie_mem' := fun hx hy => hb _ _ hx hy }
  let g := FreeLieAlgebra.lift ℝ (fun i => (⟨FreeLieAlgebra.of ℝ i, hg i⟩ : K))
  have heq : K.incl.comp g = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp [g, LieHom.comp_apply]
  have hx : (g x : FreeLieAlgebra ℝ X) = x := congrArg (fun f : _ →ₗ⁅ℝ⁆ _ => f x) heq
  rw [← hx]
  exact (g x).property

variable {X : Type*}
abbrev FL (X : Type*) := FreeLieAlgebra ℝ X
abbrev AffEnd (X : Type*) := Module.End ℝ (ℝ × FL X)

private def affine (x y : (FL X)) : (AffEnd X) where
  toFun p := (0, p.1 • y + ⁅x, p.2⁆)
  map_add' u v := by ext <;> simp [add_smul, lie_add] <;> abel
  map_smul' r u := by ext <;> simp [mul_smul, lie_smul]

private theorem affine_lie (x y u v : (FL X)) :
    ⁅affine x y, affine u v⁆ = affine ⁅x, u⁆ (⁅x, v⁆ - ⁅u, y⁆) := by
  ext p <;>
    simp [Ring.lie_def, affine, smul_sub, ← lie_lie]

private def affineAct : (FL X) →ₗ⁅ℝ⁆ (AffEnd X) :=
  FreeLieAlgebra.lift ℝ (fun i => affine (FreeLieAlgebra.of ℝ i) (FreeLieAlgebra.of ℝ i))

private def degreeOp : Module.End ℝ (FL X) :=
  { toFun := fun x => (affineAct x (1, 0)).2
    map_add' := fun x y => by simp
    map_smul' := fun r x => by simp }

private theorem degreeOp_apply (x : (FL X)) : degreeOp x = (affineAct x (1, 0)).2 := rfl

private theorem affineAct_eq (x : (FL X)) : affineAct x = affine x (degreeOp x) := by
  have h : ∃ y, affineAct x = affine x y := by
    induction x using free_induction with
    | hz => exact ⟨0, by ext p <;> simp [affine]⟩
    | ha x u hx hu =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨v, hv⟩ := hu
      refine ⟨y + v, ?_⟩
      rw [map_add, hy, hv]
      ext p <;> simp [affine, add_lie, smul_add]
    | hs r x hx =>
      obtain ⟨y, hy⟩ := hx
      refine ⟨r • y, ?_⟩
      rw [map_smul, hy]
      apply LinearMap.ext
      intro p
      apply Prod.ext <;> simp [affine, smul_lie, smul_add, smul_comm p.1 r]
    | hb x u hx hu =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨v, hv⟩ := hu
      exact ⟨_, (affineAct.map_lie _ _).trans (by rw [hy, hv, affine_lie])⟩
    | hg i =>
      exact ⟨_, FreeLieAlgebra.lift_of_apply _ _⟩
  obtain ⟨y, hy⟩ := h
  have : degreeOp x = y := by rw [degreeOp_apply, hy]; simp [affine]
  rwa [this]

private theorem degreeOp_lie (x y : (FL X)) :
    degreeOp ⁅x, y⁆ = ⁅x, degreeOp y⁆ - ⁅y, degreeOp x⁆ := by
  rw [degreeOp_apply, LieHom.map_lie, affineAct_eq x, affineAct_eq y, affine_lie]
  simp [affine]

private theorem degreeOp_gen (i : X) :
    degreeOp (FreeLieAlgebra.of ℝ i) = FreeLieAlgebra.of ℝ i := by
  rw [degreeOp_apply, affineAct, FreeLieAlgebra.lift_of_apply]
  simp [affine]

private theorem degreeOp_eq_zero {x : (FL X)} (h : degreeOp x = 0) : x = 0 := by
  let S : Submodule ℝ (FL X) := ⨆ n : ℝ, ⨆ _ : n ∈ Set.Ioi (0 : ℝ), degreeOp.eigenspace n
  have hsub : ∀ (r : ℝ) (hr : 0 < r), degreeOp.eigenspace r ≤ S := by
    intro r hr
    exact le_iSup_of_le r (le_iSup (fun _ : r ∈ Set.Ioi (0 : ℝ) => degreeOp.eigenspace r) hr)
  have hlie : ∀ u v : (FL X), u ∈ S → v ∈ S → ⁅u, v⁆ ∈ S := by
    intro u v hu hv
    refine Submodule.iSup_induction _ (motive := fun u => ⁅u, v⁆ ∈ S) hu ?_ ?_ ?_
    · intro m u hu
      refine Submodule.iSup_induction _ (motive := fun u => ⁅u, v⁆ ∈ S) hu ?_ ?_ ?_
      · intro hm u hu
        refine Submodule.iSup_induction _ (motive := fun v => ⁅u, v⁆ ∈ S) hv ?_ ?_ ?_
        · intro n v hv
          refine Submodule.iSup_induction _ (motive := fun v => ⁅u, v⁆ ∈ S) hv ?_ ?_ ?_
          · intro hn v hv
            apply hsub (m + n) (add_pos hm hn)
            rw [Module.End.mem_eigenspace_iff] at hu hv ⊢
            rw [degreeOp_lie, hu, hv, lie_smul, lie_smul, ← lie_skew v u, smul_neg, sub_neg_eq_add,
              add_smul, add_comm]
          · simp
          · intro a b ha hb
            simpa only [lie_add] using S.add_mem ha hb
        · simp
        · intro a b ha hb
          simpa only [lie_add] using S.add_mem ha hb
      · simp
      · intro a b ha hb
        simpa only [add_lie] using S.add_mem ha hb
    · simp
    · intro a b ha hb
      simpa only [add_lie] using S.add_mem ha hb
  have hx : x ∈ S := free_induction (· ∈ S) S.zero_mem
    (fun _ _ => S.add_mem) (fun r _ => S.smul_mem r) hlie
    (fun i => hsub 1 zero_lt_one (by simp [degreeOp_gen])) x
  have he : x ∈ degreeOp.eigenspace (0 : ℝ) := by simpa [Module.End.mem_eigenspace_iff] using h
  have hd : Disjoint (degreeOp.eigenspace (0 : ℝ)) S :=
    degreeOp.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  exact (Submodule.disjoint_def.mp hd) x he hx

theorem associative_free_injective :
    Function.Injective (FreeLieAlgebra.lift ℝ (FreeAlgebra.ι ℝ : X → FreeAlgebra ℝ X)) := by
  let f := FreeLieAlgebra.lift ℝ (FreeAlgebra.ι ℝ : X → FreeAlgebra ℝ X)
  let g : FreeAlgebra ℝ X →ₐ[ℝ] (AffEnd X) :=
    FreeAlgebra.lift ℝ (fun i => affine (FreeLieAlgebra.of ℝ i) (FreeLieAlgebra.of ℝ i))
  have heq : g.toLieHom.comp f = affineAct := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp [f, g, affineAct, LieHom.comp_apply]
  apply (LieHom.ker_eq_bot f).mp
  apply le_antisymm ?_ bot_le
  intro x hx
  change f x = 0 at hx
  have hz : affineAct x = 0 := by
    rw [← heq, LieHom.comp_apply, hx]
    simp
  exact degreeOp_eq_zero (by simp [degreeOp_apply, hz])

end

/-! The proposed quotient is spanned by commuting generators and symmetric iterated brackets. -/

noncomputable section

open OMA.S_mo_464808

def quo {L : Type*} [LieRing L] [LieAlgebra ℝ L] (I : LieIdeal ℝ L) : L →ₗ⁅ℝ⁆ L ⧸ I :=
  { I.toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }

theorem quo_surj {L : Type*} [LieRing L] [LieAlgebra ℝ L] (I : LieIdeal ℝ L) :
    Function.Surjective (quo I) := Quot.mk_surjective

@[simp] theorem quo_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L] (I : LieIdeal ℝ L) (x : L) :
    quo I x = 0 ↔ x ∈ I := LieSubmodule.Quotient.mk_eq_zero'

def descend {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (I : LieIdeal ℝ L) (f : L →ₗ⁅ℝ⁆ M) (h : I ≤ f.ker) : L ⧸ I →ₗ⁅ℝ⁆ M where
  toLinearMap := I.toSubmodule.liftQ f.toLinearMap (fun x hx => h hx)
  map_lie' := by
    intro x y
    obtain ⟨a, rfl⟩ := quo_surj I x
    obtain ⟨b, rfl⟩ := quo_surj I y
    rw [← (quo I).map_lie]
    exact f.map_lie a b

@[simp] theorem descend_quo {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (I : LieIdeal ℝ L) (f : L →ₗ⁅ℝ⁆ M) (h : I ≤ f.ker) (a : L) :
    descend I f h (quo I a) = f a := rfl

abbrev gD (i : PNat) : Ambient := quo ambientIdeal (D i)
abbrev gE (i : PNat) : Ambient := quo ambientIdeal (E i)

theorem gEE (i j : PNat) : ⁅gE i, gE j⁆ = 0 := by
  rw [← (quo ambientIdeal).map_lie, quo_eq_zero]
  exact LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨i, j, rfl⟩))

theorem gDE (i j : PNat) : ⁅gD i, gE j⁆ = ⁅gD j, gE i⁆ := by
  apply sub_eq_zero.mp
  rw [← (quo ambientIdeal).map_lie, ← (quo ambientIdeal).map_lie, ← map_sub, quo_eq_zero]
  exact LieSubmodule.subset_lieSpan (Or.inr (Or.inr ⟨i, j, rfl⟩))

@[simp] theorem sub_F (i j : PNat) : substitution (F i j) = ⁅gD i, gE j⁆ := by
  rw [substitution, F, FreeLieAlgebra.lift_of_apply]
  exact (quo ambientIdeal).map_lie (D i) (E j)

@[simp] theorem sub_E (i : PNat) : substitution (ε i) = gE i := by
  simp [substitution, ε]
  rfl

def ISub : LieIdeal ℝ SubalgebraFree := LieSubmodule.lieSpan ℝ SubalgebraFree subalgebraRelators
abbrev HSub := SubalgebraFree ⧸ ISub

theorem isub_le_ker : ISub ≤ substitution.ker := by
  rw [ISub, LieSubmodule.lieSpan_le]
  intro r hr
  change substitution r = 0
  rcases hr with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩
  · simp only [map_sub, sub_F, sub_eq_zero]
    exact gDE i j
  · simp only [LieHom.map_lie, sub_E, gEE]
  · simp only [map_sub, LieHom.map_lie, sub_F, sub_E, sub_eq_zero]
    calc
      _ = ⁅⁅gE i, gD j⁆, gE k⁆ + ⁅gD j, ⁅gE i, gE k⁆⁆ := leibniz_lie _ _ _
      _ = _ := by
        rw [gEE, lie_zero, add_zero, ← lie_skew (gE i) (gD j), neg_lie, lie_skew]

def theta : HSub →ₗ⁅ℝ⁆ Ambient := descend ISub substitution isub_le_ker

abbrev hE (i : PNat) : HSub := quo ISub (ε i)
abbrev hF (i j : PNat) : HSub := quo ISub (F i j)

theorem hF_symm (i j : PNat) : hF i j = hF j i := by
  apply sub_eq_zero.mp
  rw [← map_sub, quo_eq_zero]
  exact LieSubmodule.subset_lieSpan (Or.inl ⟨i, j, rfl⟩)

theorem hEE (i j : PNat) : ⁅hE i, hE j⁆ = 0 := by
  rw [← (quo ISub).map_lie, quo_eq_zero]
  exact LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨i, j, rfl⟩))

theorem hEF (i j k : PNat) : ⁅hE i, hF j k⁆ = ⁅hE k, hF j i⁆ := by
  apply sub_eq_zero.mp
  rw [← (quo ISub).map_lie, ← (quo ISub).map_lie, ← map_sub, quo_eq_zero]
  exact LieSubmodule.subset_lieSpan (Or.inr (Or.inr ⟨i, j, k, rfl⟩))

theorem h_induction (p : HSub → Prop)
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (r : ℝ) x, p x → p (r • x))
    (hb : ∀ x y, p x → p y → p ⁅x,y⁆)
    (he : ∀ i, p (hE i)) (hf : ∀ i j, p (hF i j)) (x : HSub) : p x := by
  obtain ⟨x, rfl⟩ := quo_surj ISub x
  apply free_induction (fun y => p (quo ISub y)) _ _ _ _ _ x
  · simpa only [map_zero] using hz
  · intro a b ha' hb'
    rw [map_add]
    exact ha _ _ ha' hb'
  · intro r a ha'
    rw [map_smul]
    exact hs _ _ ha'
  · intro a b ha' hb'
    rw [LieHom.map_lie]
    exact hb _ _ ha' hb'
  · rintro (⟨i,j⟩ | i)
    · exact hf i j
    · exact he i

def yRaw : List PNat → HSub
  | i :: j :: k :: is => ⁅yRaw (j :: k :: is), hE i⁆
  | [i, j] => hF i j
  | _ => 0

theorem yRaw_cons (i : PNat) {l : List PNat} (hl : 2 ≤ l.length) :
    yRaw (i :: l) = ⁅yRaw l, hE i⁆ := by
  rcases l with _ | ⟨j, _ | ⟨k,l⟩⟩ <;> simp_all [yRaw]

private theorem yRaw_cons_congr {l m : List PNat} (h : l.Perm m) (H : yRaw l = yRaw m) (i : PNat) :
    yRaw (i :: l) = yRaw (i :: m) := by
  by_cases hl : 2 ≤ l.length
  · rw [yRaw_cons i hl, yRaw_cons i (h.length_eq ▸ hl), H]
  · have heq : l = m := by
      rcases l with _ | ⟨a, _ | ⟨b,l⟩⟩
      · simpa using h
      · simpa using h
      · simp at hl
    rw [heq]

theorem yRaw_perm {l m : List PNat} (h : l.Perm m) : yRaw l = yRaw m := by
  induction h with
  | nil => rfl
  | cons i h ih => exact yRaw_cons_congr h ih i
  | @swap i j l =>
    rcases l with _ | ⟨k, _ | ⟨a,l⟩⟩
    · exact hF_symm j i
    · change ⁅hF i k, hE j⁆ = ⁅hF j k, hE i⁆
      have he : ⁅hE j, hF i k⁆ = ⁅hE i, hF j k⁆ := by
        rw [hF_symm i k, hEF j k i, hF_symm k j]
      rw [← lie_skew (hF i k) (hE j), ← lie_skew (hF j k) (hE i), he]
    · change ⁅⁅yRaw (k :: a :: l), hE i⁆, hE j⁆ = ⁅⁅yRaw (k :: a :: l), hE j⁆, hE i⁆
      have he := leibniz_lie (yRaw (k :: a :: l)) (hE i) (hE j)
      rw [hEE, lie_zero, ← lie_skew (hE i) ⁅yRaw (k :: a :: l), hE j⁆] at he
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he.symm)
  | trans _ _ ih ih' => exact ih.trans ih'

abbrev YIndex := {l : List PNat // 2 ≤ l.length ∧ l.Pairwise (· ≤ ·)}

def yH (t : YIndex) : HSub := yRaw t.1.reverse

def yLift : FL YIndex →ₗ⁅ℝ⁆ HSub := FreeLieAlgebra.lift ℝ yH

def canon (l : List PNat) (hl : 2 ≤ l.length) : YIndex :=
  ⟨(l : Multiset PNat).sort, by simpa using hl, Multiset.pairwise_sort ..⟩

theorem canon_perm (l : List PNat) (hl : 2 ≤ l.length) : (canon l hl).1.Perm l := by
  rw [← Multiset.coe_eq_coe]
  exact Multiset.sort_eq (r := (· ≤ ·)) (l : Multiset PNat)

theorem yH_canon (l : List PNat) (hl : 2 ≤ l.length) : yH (canon l hl) = yRaw l :=
  yRaw_perm ((List.reverse_perm _).trans (canon_perm l hl))

theorem hF_in_yLift (i j : PNat) : hF i j ∈ yLift.range := by
  rw [LieHom.mem_range]
  refine ⟨FreeLieAlgebra.of ℝ (canon [i,j] (by simp)), ?_⟩
  rw [yLift, FreeLieAlgebra.lift_of_apply, yH_canon]
  rfl

theorem yLift_bracket_E (x : HSub) (hx : x ∈ yLift.range) (i : PNat) :
    ⁅x, hE i⁆ ∈ yLift.range := by
  obtain ⟨u, rfl⟩ := (LieHom.mem_range _ _).1 hx
  clear hx
  induction u using free_induction with
  | hz => simp
  | ha a b ha hb =>
    simpa only [map_add, add_lie] using yLift.range.add_mem ha hb
  | hs r a ha =>
    simpa only [map_smul, smul_lie] using yLift.range.smul_mem r ha
  | hb a b ha hb =>
    rw [LieHom.map_lie, lie_lie]
    exact yLift.range.sub_mem (yLift.range.lie_mem (LieHom.mem_range_self _ _) hb)
      (yLift.range.lie_mem (LieHom.mem_range_self _ _) ha)
  | hg t =>
    rw [yLift, FreeLieAlgebra.lift_of_apply]
    change ⁅yH t, hE i⁆ ∈ yLift.range
    let l := i :: t.1.reverse
    have hl : 2 ≤ l.length := by
      dsimp [l]
      rw [List.length_reverse]
      exact t.2.1.trans (Nat.le_succ _)
    rw [LieHom.mem_range]
    refine ⟨FreeLieAlgebra.of ℝ (canon l hl), ?_⟩
    rw [yLift, FreeLieAlgebra.lift_of_apply, yH_canon]
    exact yRaw_cons i (by simpa using t.2.1)

def epsLin : (PNat →₀ ℝ) →ₗ[ℝ] HSub := Finsupp.linearCombination ℝ hE

@[simp] theorem epsLin_single (i : PNat) : epsLin (Finsupp.single i 1) = hE i := by
  simp [epsLin]

theorem h_decompose (x : HSub) : ∃ y : FL YIndex, ∃ b : PNat →₀ ℝ, x = yLift y + epsLin b := by
  let K := yLift.range
  have kbr (x : HSub) (hx : x ∈ K) (b : PNat →₀ ℝ) : ⁅x, epsLin b⁆ ∈ K := by
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simpa only [map_add, lie_add] using K.add_mem hp hq
    | single i r =>
      rw [← Finsupp.smul_single_one, map_smul, epsLin_single, lie_smul]
      exact K.smul_mem r (yLift_bracket_E x hx i)
  have ebr (a b : PNat →₀ ℝ) : ⁅epsLin a, epsLin b⁆ = 0 := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [add_lie, hp, hq]
    | single i r =>
      rw [← Finsupp.smul_single_one, map_smul, epsLin_single, smul_lie]
      suffices ⁅hE i, epsLin b⁆ = 0 by rw [this, smul_zero]
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => simp [lie_add, hp, hq]
      | single j s => rw [← Finsupp.smul_single_one, map_smul, epsLin_single, lie_smul, hEE, smul_zero]
  induction x using h_induction with
  | hz => exact ⟨0, 0, by simp⟩
  | ha x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,f,rfl⟩ := hy
    refine ⟨a+c, b+f, ?_⟩
    simp only [map_add]
    abel
  | hs r x hx =>
    obtain ⟨a,b,rfl⟩ := hx
    exact ⟨r • a, r • b, by simp [smul_add]⟩
  | hb x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,f,rfl⟩ := hy
    have hm : ⁅yLift a + epsLin b, yLift c + epsLin f⁆ ∈ K := by
      simp only [lie_add, add_lie, ebr, add_zero]
      exact K.add_mem (K.add_mem (K.lie_mem (LieHom.mem_range_self _ _)
        (LieHom.mem_range_self _ _))
        (by rw [← lie_skew]; exact K.neg_mem (kbr _ (LieHom.mem_range_self _ _) _)))
        (kbr _ (LieHom.mem_range_self _ _) _)
    obtain ⟨v, hv⟩ := (LieHom.mem_range _ _).1 hm
    exact ⟨v, 0, by simpa using hv.symm⟩
  | he i => exact ⟨0, Finsupp.single i 1, by simp⟩
  | hf i j =>
    obtain ⟨v, hv⟩ := (LieHom.mem_range _ _).1 (hF_in_yLift i j)
    exact ⟨v, 0, by simpa using hv.symm⟩

end

/-! The word reduction rules and the four overlapping cases. -/

noncomputable section

abbrev Letter := PNat ⊕ₗ PNat
abbrev Word := List Letter
abbrev WA := MonoidAlgebra ℝ (FreeMonoid Letter)

def d (i : PNat) : Letter := Sum.inrₗ i
def e (i : PNat) : Letter := Sum.inlₗ i

@[simp] theorem d_lt_d {i j : PNat} : d i < d j ↔ i < j := Sum.Lex.inr_lt_inr_iff
@[simp] theorem e_lt_e {i j : PNat} : e i < e j ↔ i < j := Sum.Lex.inl_lt_inl_iff
@[simp] theorem e_lt_d (i j : PNat) : e i < d j := Sum.Lex.inl_lt_inr _ _
@[simp] theorem not_d_lt_e (i j : PNat) : ¬d i < e j := Sum.Lex.not_inr_lt_inl
@[simp] theorem d_eq_d {i j : PNat} : d i = d j ↔ i = j := by simp [d, Sum.inrₗ]
@[simp] theorem e_eq_e {i j : PNat} : e i = e j ↔ i = j := by simp [e, Sum.inlₗ]
@[simp] theorem d_ne_e (i j : PNat) : d i ≠ e j := Sum.inr_ne_inl
@[simp] theorem e_ne_d (i j : PNat) : e i ≠ d j := Sum.inl_ne_inr

def Wlt : Word → Word → Prop := List.Shortlex (· < ·)

theorem wlt_wf : WellFounded Wlt :=
  by
  have hn : WellFounded ((· < ·) : ℕ → ℕ → Prop) := Nat.lt_wfRel.wf
  have hp : WellFounded ((· < ·) : PNat → PNat → Prop) :=
    InvImage.wf (fun i : PNat => (i : ℕ)) hn
  exact List.Shortlex.wf (Sum.lex_wf hp hp)

theorem lex_append_right {u v : Word} (h : List.Lex (· < ·) u v)
    (hlen : u.length = v.length) (s : Word) :
    List.Lex (· < ·) (u ++ s) (v ++ s) := by
  induction h with
  | nil => simp at hlen
  | rel h => exact List.Lex.rel h
  | cons h ih => exact .cons (ih (by simpa using hlen))

theorem wlt_append_left (p : Word) {u v : Word} (h : Wlt u v) : Wlt (p ++ u) (p ++ v) :=
  List.Shortlex.append_left h p

theorem wlt_append_right {u v : Word} (h : Wlt u v) (s : Word) : Wlt (u ++ s) (v ++ s) := by
  change List.Shortlex (· < ·) u v at h
  rcases List.shortlex_def.mp h with hl | ⟨hl, he⟩
  · exact List.Shortlex.of_length_lt (by simpa using hl)
  · exact List.Shortlex.of_lex (by simp [hl]) (lex_append_right he hl s)

theorem wlt_context (p s : Word) {u v : Word} (h : Wlt u v) :
    Wlt (p ++ u ++ s) (p ++ v ++ s) :=
  wlt_append_right (wlt_append_left p h) s

theorem wlt_trans {u v w : Word} (h : Wlt u v) (g : Wlt v w) : Wlt u w := by
  change List.Shortlex (· < ·) u v at h
  change List.Shortlex (· < ·) v w at g
  rcases List.shortlex_def.mp h with hl | ⟨hl, he⟩ <;>
    rcases List.shortlex_def.mp g with gl | ⟨gl, ge⟩
  · exact List.Shortlex.of_length_lt (hl.trans gl)
  · exact List.Shortlex.of_length_lt (hl.trans_le gl.le)
  · exact List.Shortlex.of_length_lt (hl.le.trans_lt gl)
  · exact List.Shortlex.of_lex (hl.trans gl) (List.lex_trans (fun h g => lt_trans h g) he ge)

theorem not_wlt_self (u : Word) : ¬Wlt u u := wlt_wf.irrefl.irrefl u

def bad : Letter → Letter → Prop
  | Sum.inlₗ i, Sum.inlₗ j => j < i
  | Sum.inrₗ i, Sum.inrₗ j => j < i
  | Sum.inrₗ i, Sum.inlₗ j => j < i
  | Sum.inlₗ _, Sum.inrₗ _ => False

@[simp] theorem bad_dd (i j : PNat) : bad (d i) (d j) ↔ j < i := Iff.rfl
@[simp] theorem bad_ee (i j : PNat) : bad (e i) (e j) ↔ j < i := Iff.rfl
@[simp] theorem bad_de (i j : PNat) : bad (d i) (e j) ↔ j < i := Iff.rfl
@[simp] theorem bad_ed (i j : PNat) : ¬bad (e i) (d j) := id

def pairTerms (a b : Letter) (k : Fin 3) : ℝ × (Letter × Letter) :=
  match ofLex a, ofLex b with
  | Sum.inr j, Sum.inl i =>
    if k = 0 then (1, e i, d j)
    else if k = 1 then (1, d i, e j)
    else (-1, e j, d i)
  | _, _ => (if k = 0 then 1 else 0, b, a)

def rhs {M : Type*} [AddCommMonoid M] [Module ℝ M] (a b : Letter)
    (f : Letter → Letter → M) : M :=
  ∑ k : Fin 3, (pairTerms a b k).1 • f (pairTerms a b k).2.1 (pairTerms a b k).2.2

@[simp] theorem rhs_dd {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (i j : PNat) (f : Letter → Letter → M) : rhs (d i) (d j) f = f (d j) (d i) := by
  simp [rhs, pairTerms, d, Sum.inrₗ, Fin.sum_univ_three]

@[simp] theorem rhs_ee {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (i j : PNat) (f : Letter → Letter → M) : rhs (e i) (e j) f = f (e j) (e i) := by
  simp [rhs, pairTerms, e, Sum.inlₗ, Fin.sum_univ_three]

@[simp] theorem rhs_de {M : Type*} [AddCommGroup M] [Module ℝ M]
    (i j : PNat) (f : Letter → Letter → M) :
    rhs (d i) (e j) f = f (e j) (d i) + f (d j) (e i) - f (e i) (d j) := by
  simp [rhs, pairTerms, d, e, Sum.inrₗ, Sum.inlₗ, Fin.sum_univ_three, sub_eq_add_neg]

theorem pairTerms_decrease {a b : Letter} (h : bad a b) (k : Fin 3) :
    (pairTerms a b k).2.1 < a := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change (pairTerms (e i) (e j) k).2.1 < e i
      simpa [pairTerms, e, Sum.inlₗ, Sum.Lex.inl_lt_inl_iff] using (bad_ee i j).1 h
    | inr j => exact False.elim h
  | inr i =>
    cases b with
    | inl j =>
      change (pairTerms (d i) (e j) k).2.1 < d i
      have hji := (bad_de i j).1 h
      fin_cases k <;> simp [pairTerms, e, d, Sum.inlₗ, Sum.inrₗ, Sum.Lex.inl_lt_inr, Sum.Lex.inr_lt_inr_iff, hji]
    | inr j =>
      change (pairTerms (d i) (d j) k).2.1 < d i
      simpa [pairTerms, d, Sum.inrₗ, Sum.Lex.inr_lt_inr_iff] using (bad_dd i j).1 h

theorem pair_context_lt (p s : Word) {a b : Letter} (h : bad a b) (k : Fin 3) :
    Wlt (p ++ (pairTerms a b k).2.1 :: (pairTerms a b k).2.2 :: s) (p ++ a :: b :: s) :=
  wlt_append_left p <| List.Shortlex.of_lex rfl <| List.Lex.rel (pairTerms_decrease h k)

def wordBasis (w : Word) : WA := MonoidAlgebra.single (FreeMonoid.ofList w) 1

@[simp] theorem wordBasis_mul (u v : Word) :
    wordBasis u * wordBasis v = wordBasis (u ++ v) := by
  simp [wordBasis, MonoidAlgebra.single_mul_single]

@[simp] theorem wordBasis_nil : wordBasis [] = 1 := rfl

def Consistent (f : Word → WA) (w : Word) : Prop :=
  ∀ (p s : Word) (a b : Letter), w = p ++ a :: b :: s → bad a b →
    f w = rhs a b (fun x y => f (p ++ x :: y :: s))

theorem overlap (f : Word → WA) (p s : Word) (a b c : Letter) (hab : bad a b)
    (hbc : bad b c) (H : ∀ v, Wlt v (p ++ a :: b :: c :: s) → Consistent f v) :
    rhs a b (fun x y => f (p ++ x :: y :: c :: s)) =
    rhs b c (fun x y => f (p ++ a :: x :: y :: s)) := by
  let F (x y z : Letter) := f (p ++ x :: y :: z :: s)
  change rhs a b (fun x y => F x y c) = rhs b c (fun x y => F a x y)
  have L (x y z : Letter) (h : List.Lex (· < ·) [x,y,z] [a,b,c]) (hxy : bad x y) :
      F x y z = rhs x y (fun u v => F u v z) :=
    H _ (by simpa [List.append_assoc] using wlt_context p s (List.Shortlex.of_lex (by rfl) h))
      p (z :: s) x y rfl hxy
  have R (x y z : Letter) (h : List.Lex (· < ·) [x,y,z] [a,b,c]) (hyz : bad y z) :
      F x y z = rhs y z (fun u v => F x u v) := by
    simpa only [F, List.append_assoc, List.singleton_append] using
      H _ (by simpa [List.append_assoc] using wlt_context p s (List.Shortlex.of_lex (by rfl) h)) (p ++ [x]) s y z
        (by simp [List.append_assoc]) hyz
  cases a with
  | inl k =>
    cases b with
    | inr j => exact False.elim hab
    | inl j =>
      cases c with
      | inr i => exact False.elim hbc
      | inl i =>
        change rhs (e k) (e j) (fun x y => F x y (e i)) =
          rhs (e j) (e i) (fun x y => F (e k) x y)
        change j < k at hab
        change i < j at hbc
        have hic := hbc.trans hab
        simp only [rhs_ee]
        have l₁ := R (e j) (e k) (e i) (List.Lex.rel ((e_lt_e).2 hab)) (bad_ee .. |>.2 hic)
        have l₂ := L (e j) (e i) (e k) (List.Lex.rel ((e_lt_e).2 hab)) (bad_ee .. |>.2 hbc)
        have r₁ := L (e k) (e i) (e j) (List.Lex.cons (List.Lex.rel ((e_lt_e).2 hbc))) (bad_ee .. |>.2 hic)
        have r₂ := R (e i) (e k) (e j) (List.Lex.rel ((e_lt_e).2 hic)) (bad_ee .. |>.2 hab)
        simp only [rhs_ee] at l₁ l₂ r₁ r₂
        rw [l₁, l₂, r₁, r₂]
  | inr k =>
    cases b with
    | inl j =>
      cases c with
      | inr i => exact False.elim hbc
      | inl i =>
        change rhs (d k) (e j) (fun x y => F x y (e i)) =
          rhs (e j) (e i) (fun x y => F (d k) x y)
        change j < k at hab
        change i < j at hbc
        have hic := hbc.trans hab
        simp only [rhs_ee, rhs_de]
        -- DEE expansion.
        have step0 := R (e j) (d k) (e i)
          (List.Lex.rel (e_lt_d _ _)) ((bad_de ..).2 hic)
        have step1 := L (e j) (e i) (d k)
          (List.Lex.rel (e_lt_d _ _)) ((bad_ee ..).2 hbc)
        have step2 := R (d j) (e k) (e i)
          (List.Lex.rel ((d_lt_d).2 hab)) ((bad_ee ..).2 hic)
        have step3 := L (d j) (e i) (e k)
          (List.Lex.rel ((d_lt_d).2 hab)) ((bad_de ..).2 hbc)
        have step4 := R (e k) (d j) (e i)
          (List.Lex.rel (e_lt_d _ _)) ((bad_de ..).2 hbc)
        have step5 := L (e k) (e i) (d j)
          (List.Lex.rel (e_lt_d _ _)) ((bad_ee ..).2 hic)
        have step6 := L (e k) (e j) (d i)
          (List.Lex.rel (e_lt_d _ _)) ((bad_ee ..).2 hab)
        have step7 := L (d k) (e i) (e j)
          (List.Lex.cons (List.Lex.rel ((e_lt_e).2 hbc))) ((bad_de ..).2 hic)
        have step8 := R (e i) (d k) (e j)
          (List.Lex.rel (e_lt_d _ _)) ((bad_de ..).2 hab)
        have step9 := R (d i) (e k) (e j)
          (List.Lex.rel ((d_lt_d).2 hic)) ((bad_ee ..).2 hab)
        simp only [rhs_de, rhs_ee] at step0 step1 step2 step3 step4 step5 step6 step7 step8 step9
        simp only [step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
        abel
    | inr j =>
      cases c with
      | inl i =>
        change rhs (d k) (d j) (fun x y => F x y (e i)) =
          rhs (d j) (e i) (fun x y => F (d k) x y)
        change j < k at hab
        change i < j at hbc
        have hic := hbc.trans hab
        simp only [rhs_dd, rhs_de]
        -- DDE expansion.
        have step0 := R (d j) (d k) (e i)
          (List.Lex.rel ((d_lt_d).2 hab)) ((bad_de ..).2 hic)
        have step1 := L (d j) (e i) (d k)
          (List.Lex.rel ((d_lt_d).2 hab)) ((bad_de ..).2 hbc)
        have step2 := L (d j) (d i) (e k)
          (List.Lex.rel ((d_lt_d).2 hab)) ((bad_dd ..).2 hbc)
        have step3 := L (d k) (e i) (d j)
          (List.Lex.cons (List.Lex.rel (e_lt_d _ _))) ((bad_de ..).2 hic)
        have step4 := R (e i) (d k) (d j)
          (List.Lex.rel (e_lt_d _ _)) ((bad_dd ..).2 hab)
        have step5 := L (d k) (d i) (e j)
          (List.Lex.cons (List.Lex.rel ((d_lt_d).2 hbc))) ((bad_dd ..).2 hic)
        have step6 := R (d i) (d k) (e j)
          (List.Lex.rel ((d_lt_d).2 hic)) ((bad_de ..).2 hab)
        have step7 := L (d k) (e j) (d i)
          (List.Lex.cons (List.Lex.rel (e_lt_d _ _))) ((bad_de ..).2 hab)
        have step8 := R (e j) (d k) (d i)
          (List.Lex.rel (e_lt_d _ _)) ((bad_dd ..).2 hic)
        have step9 := R (e k) (d j) (d i)
          (List.Lex.rel (e_lt_d _ _)) ((bad_dd ..).2 hbc)
        simp only [rhs_dd, rhs_de] at step0 step1 step2 step3 step4 step5 step6 step7 step8 step9
        simp only [step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
        abel
      | inr i =>
        change rhs (d k) (d j) (fun x y => F x y (d i)) =
          rhs (d j) (d i) (fun x y => F (d k) x y)
        change j < k at hab
        change i < j at hbc
        have hic := hbc.trans hab
        simp only [rhs_dd]
        have l₁ := R (d j) (d k) (d i) (List.Lex.rel ((d_lt_d).2 hab)) (bad_dd .. |>.2 hic)
        have l₂ := L (d j) (d i) (d k) (List.Lex.rel ((d_lt_d).2 hab)) (bad_dd .. |>.2 hbc)
        have r₁ := L (d k) (d i) (d j) (List.Lex.cons (List.Lex.rel ((d_lt_d).2 hbc))) (bad_dd .. |>.2 hic)
        have r₂ := R (d i) (d k) (d j) (List.Lex.rel ((d_lt_d).2 hic)) (bad_dd .. |>.2 hab)
        simp only [rhs_dd] at l₁ l₂ r₁ r₂
        rw [l₁, l₂, r₁, r₂]

end

/-! Normal form is independent of the reduction site and kills the rewrite ideal. -/

noncomputable section

def outcome (f : Word → WA) (p s : Word) (a b : Letter) : WA :=
  rhs a b (fun x y => f (p ++ x :: y :: s))

private theorem disjoint_outcomes (f : Word → WA) (p q s : Word) (a b c z : Letter)
    (hab : bad a b) (hcz : bad c z)
    (H : ∀ v, Wlt v (p ++ a :: b :: (q ++ c :: z :: s)) → Consistent f v) :
    outcome f p (q ++ c :: z :: s) a b = outcome f (p ++ a :: b :: q) s c z := by
  let x (k : Fin 3) := (pairTerms a b k).2.1
  let y (k : Fin 3) := (pairTerms a b k).2.2
  let u (k : Fin 3) := (pairTerms c z k).2.1
  let v (k : Fin 3) := (pairTerms c z k).2.2
  have hl (k : Fin 3) :
      f (p ++ x k :: y k :: (q ++ c :: z :: s)) =
        rhs c z (fun u v => f (p ++ x k :: y k :: (q ++ u :: v :: s))) := by
    simpa only [List.append_assoc, List.cons_append] using
      H _ (pair_context_lt p _ hab k) (p ++ x k :: y k :: q) s c z
        (by simp [List.append_assoc, x, y]) hcz
  have hr (k : Fin 3) :
      f (p ++ a :: b :: (q ++ u k :: v k :: s)) =
        rhs a b (fun x y => f (p ++ x :: y :: (q ++ u k :: v k :: s))) := by
    apply H _ _ p _ a b rfl hab
    simpa only [List.append_assoc, List.cons_append] using
      pair_context_lt (p ++ a :: b :: q) s hcz k
  simp only [outcome, rhs, List.append_assoc, List.cons_append]
  change (∑ k, (pairTerms a b k).1 • f (p ++ x k :: y k :: (q ++ c :: z :: s))) =
    ∑ k, (pairTerms c z k).1 • f (p ++ a :: b :: (q ++ u k :: v k :: s))
  simp_rw [hl, hr, rhs, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm ((pairTerms c z _).1)]
  rfl

private theorem fork_prefix (f : Word → WA) (p s p' s' : Word) (a b c z : Letter)
    (hp : p <+: p') (eq : p ++ a :: b :: s = p' ++ c :: z :: s')
    (hab : bad a b) (hcz : bad c z)
    (H : ∀ v, Wlt v (p ++ a :: b :: s) → Consistent f v) :
    outcome f p s a b = outcome f p' s' c z := by
  obtain ⟨t, rfl⟩ := hp
  have he : a :: b :: s = t ++ c :: z :: s' := by
    simpa [List.append_assoc] using eq
  rcases t with _ | ⟨x, _ | ⟨y,t⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    obtain ⟨hx, hc, hs⟩ := he
    subst x
    subst c
    subst s
    simpa only [outcome, List.append_assoc, List.cons_append, List.nil_append] using
      overlap f p s' a b z hab hcz H
  · simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨hx, hy, hs⟩ := he
    subst x
    subst y
    subst s
    exact disjoint_outcomes f p t s' a b c z hab hcz H

structure Site (w : Word) where
  p : Word
  s : Word
  a : Letter
  b : Letter
  eq : w = p ++ a :: b :: s
  bad_pair : bad a b

def Site.output {w : Word} (o : Site w) (f : Word → WA) : WA :=
  outcome f o.p o.s o.a o.b

theorem Site.fork {w : Word} (o t : Site w) (f : Word → WA)
    (H : ∀ v, Wlt v w → Consistent f v) :
    o.output f = t.output f := by
  have hpo : o.p <+: w := (congrArg (fun w => o.p <+: w) o.eq).mpr (List.prefix_append _ _)
  have hpt : t.p <+: w := (congrArg (fun w => t.p <+: w) t.eq).mpr (List.prefix_append _ _)
  rcases List.prefix_or_prefix_of_prefix hpo hpt with hp | hp
  · exact fork_prefix f _ _ _ _ _ _ _ _ hp (o.eq.symm.trans t.eq) o.bad_pair t.bad_pair
      (fun v h => H v ((congrArg (Wlt v) o.eq).mpr h))
  · symm
    exact fork_prefix f _ _ _ _ _ _ _ _ hp (t.eq.symm.trans o.eq) t.bad_pair o.bad_pair
      (fun v h => H v ((congrArg (Wlt v) t.eq).mpr h))

def Site.term {w : Word} (o : Site w) (k : Fin 3) : Word :=
  o.p ++ (pairTerms o.a o.b k).2.1 :: (pairTerms o.a o.b k).2.2 :: o.s

theorem Site.term_lt {w : Word} (o : Site w) (k : Fin 3) : Wlt (o.term k) w := by
  exact (congrArg (Wlt (o.term k)) o.eq).mpr (pair_context_lt o.p o.s o.bad_pair k)

def IsNormal (w : Word) : Prop := ¬ Nonempty (Site w)

def normStep (w : Word) (rec : (v : Word) → Wlt v w → WA) : WA := by
  classical
  exact if h : Nonempty (Site w) then
      let o := Classical.choice h
      ∑ k, (pairTerms o.a o.b k).1 • rec (o.term k) (o.term_lt k)
    else wordBasis w

def nf : Word → WA := wlt_wf.fix normStep

theorem nf_eq (w : Word) : nf w = normStep w (fun v _ => nf v) :=
  wlt_wf.fix_eq normStep w

theorem nf_normal {w : Word} (h : IsNormal w) : nf w = wordBasis w := by
  rw [nf_eq, normStep, dif_neg h]

theorem nf_consistent (w : Word) : Consistent nf w := by
  induction w using wlt_wf.induction with
  | h w ih =>
    intro p s a b eq h
    let o : Site w := ⟨p,s,a,b,eq,h⟩
    have hn : Nonempty (Site w) := ⟨o⟩
    rw [nf_eq, normStep, dif_pos hn]
    exact (Classical.choice hn).fork o nf ih

def normLin : WA →ₗ[ℝ] WA :=
  (MonoidAlgebra.basis (FreeMonoid Letter) ℝ).constr ℝ (fun w => nf (FreeMonoid.toList w))

@[simp] theorem normLin_wordBasis (w : Word) : normLin (wordBasis w) = nf w := by
  rw [wordBasis, ← MonoidAlgebra.basis_apply, normLin, Module.Basis.constr_basis]
  rfl

def relPoly (a b : Letter) : WA := wordBasis [a,b] - rhs a b (fun a b => wordBasis [a,b])

def relSet : Set WA := {x | ∃ a b, bad a b ∧ x = relPoly a b}

def rewriteIdeal : TwoSidedIdeal WA := TwoSidedIdeal.span relSet

abbrev Model := rewriteIdeal.ringCon.Quotient
def toModel : WA →ₐ[ℝ] Model := rewriteIdeal.ringCon.mkₐ ℝ

theorem toModel_zero_iff (x : WA) : toModel x = 0 ↔ x ∈ rewriteIdeal :=
  Quotient.eq'

theorem model_rule (a b : Letter) (h : bad a b) :
    toModel (wordBasis [a,b]) = toModel (rhs a b (fun a b => wordBasis [a,b])) := by
  rw [← sub_eq_zero, ← map_sub, toModel_zero_iff]
  exact TwoSidedIdeal.subset_span ⟨a,b,h,rfl⟩

theorem normLin_context (a b : Letter) (h : bad a b) (p s : Word) :
    normLin (wordBasis p * relPoly a b * wordBasis s) = 0 := by
  have hc := nf_consistent (p ++ a :: b :: s) p s a b rfl h
  unfold relPoly rhs
  simp only [mul_sub, sub_mul, map_sub, wordBasis_mul, normLin_wordBasis, Finset.mul_sum,
    Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_sum, map_smul,
    List.append_assoc, List.cons_append, List.nil_append, sub_eq_zero]
  exact hc

theorem normLin_rel (a b : Letter) (h : bad a b) (u v : WA) :
    normLin (u * relPoly a b * v) = 0 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [add_mul, hp, hq]
  | single w r =>
    have hw : (MonoidAlgebra.single w r : WA) = r • wordBasis (FreeMonoid.toList w) := by
      simp [wordBasis, MonoidAlgebra.smul_single]
    rw [hw, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, map_smul]
    suffices normLin (wordBasis (FreeMonoid.toList w) * relPoly a b * v) = 0 by
      rw [this, smul_zero]
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp [mul_add, hp, hq]
    | single w' r' =>
      have hw' : (MonoidAlgebra.single w' r' : WA) = r' • wordBasis (FreeMonoid.toList w') := by
        simp [wordBasis, MonoidAlgebra.smul_single]
      rw [hw', Algebra.mul_smul_comm, map_smul, normLin_context a b h, smul_zero]

theorem normLin_kills {x : WA} (hx : x ∈ rewriteIdeal) : normLin x = 0 := by
  suffices h : ∀ u v : WA, normLin (u * x * v) = 0 by simpa using h 1 1
  change x ∈ TwoSidedIdeal.span relSet at hx
  induction hx using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨a,b,h,rfl⟩ := hx
    exact normLin_rel a b h
  | zero => simp
  | add x y hx hy ihx ihy => intro u v; simp [mul_add, add_mul, ihx, ihy]
  | neg x hx ih => intro u v; simp [ih]
  | left_absorb a x hx ih => intro u v; simpa only [mul_assoc] using ih (u*a) v
  | right_absorb b x hx ih => intro u v; simpa only [mul_assoc] using ih u (b*v)

end

/-! Lower terms stay lower under multiplication and normalization. -/

noncomputable section

def lower (w : Word) : Submodule ℝ WA :=
  Submodule.span ℝ {x | ∃ v, Wlt v w ∧ x = wordBasis v}

theorem basis_mem_lower {v w : Word} (hv : Wlt v w) : wordBasis v ∈ lower w :=
  Submodule.subset_span ⟨v,hv,rfl⟩

theorem lower_mono {v w : Word} (hv : Wlt v w) : lower v ≤ lower w := by
  apply Submodule.span_le.2
  rintro _ ⟨u, hu, rfl⟩
  exact basis_mem_lower (wlt_trans hu hv)

def coeffLin (w : Word) : WA →ₗ[ℝ] ℝ :=
  (Finsupp.lapply (FreeMonoid.ofList w)).comp
    (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

@[simp] theorem coeff_wordBasis_self (w : Word) : coeffLin w (wordBasis w) = 1 := by
  simp [coeffLin, wordBasis]

theorem coeff_wordBasis_ne {v w : Word} (h : w ≠ v) : coeffLin w (wordBasis v) = 0 := by
  classical
  have h' : FreeMonoid.ofList v ≠ FreeMonoid.ofList w := fun he =>
    h ((congrArg FreeMonoid.toList he).symm)
  simp [coeffLin, wordBasis, Finsupp.single_apply, h', Ne.symm h']

theorem coeff_of_lower {v w : Word} (h : ¬Wlt w v) {x : WA} (hx : x ∈ lower v) :
    coeffLin w x = 0 := by
  have hsub : lower v ≤ (coeffLin w).ker := by
    apply Submodule.span_le.2
    rintro _ ⟨u,hu,rfl⟩
    exact coeff_wordBasis_ne (fun e => h (e.symm ▸ hu))
  exact hsub hx

theorem lower_mul_basis {u : Word} (v : Word) {a : WA} (ha : a ∈ lower u) :
    a * wordBasis v ∈ lower (u ++ v) := by
  let m : WA →ₗ[ℝ] WA := LinearMap.mulRight ℝ (wordBasis v)
  have hm : lower u ≤ (lower (u ++ v)).comap m := by
    apply Submodule.span_le.2
    rintro _ ⟨u', hu', rfl⟩
    change wordBasis u' * wordBasis v ∈ lower (u ++ v)
    rw [wordBasis_mul]
    exact basis_mem_lower (wlt_append_right hu' v)
  exact hm ha

theorem basis_mul_lower (u : Word) {v : Word} {b : WA} (hb : b ∈ lower v) :
    wordBasis u * b ∈ lower (u ++ v) := by
  let m : WA →ₗ[ℝ] WA := LinearMap.mulLeft ℝ (wordBasis u)
  have hm : lower v ≤ (lower (u ++ v)).comap m := by
    apply Submodule.span_le.2
    rintro _ ⟨v', hv', rfl⟩
    change wordBasis u * wordBasis v' ∈ lower (u ++ v)
    rw [wordBasis_mul]
    exact basis_mem_lower (wlt_append_left u hv')
  exact hm hb

theorem lower_mul_lower {u v : Word} {a b : WA} (ha : a ∈ lower u) (hb : b ∈ lower v) :
    a * b ∈ lower (u ++ v) := by
  let m : WA →ₗ[ℝ] WA := LinearMap.mulRight ℝ b
  have hm : lower u ≤ (lower (u ++ v)).comap m := by
    apply Submodule.span_le.2
    rintro _ ⟨u', hu', rfl⟩
    exact lower_mono (wlt_append_right hu' v) (basis_mul_lower u' hb)
  exact hm ha

def Leading (w : Word) (x : WA) : Prop := x - wordBasis w ∈ lower w

theorem lead_basis (w : Word) : Leading w (wordBasis w) := by simp [Leading]

theorem lead_mul {u v : Word} {a b : WA} (ha : Leading u a) (hb : Leading v b) :
    Leading (u ++ v) (a*b) := by
  have he : a*b - wordBasis (u ++ v) =
      (a - wordBasis u) * wordBasis v + wordBasis u * (b - wordBasis v) +
        (a - wordBasis u) * (b - wordBasis v) := by
    rw [← wordBasis_mul]
    noncomm_ring
  unfold Leading
  rw [he]
  exact (lower _).add_mem ((lower _).add_mem (lower_mul_basis v ha) (basis_mul_lower u hb))
    (lower_mul_lower ha hb)

theorem lead_mem_lower {v w : Word} {x : WA} (h : Wlt v w) (hx : Leading v x) :
    x ∈ lower w := by
  have hh := (lower w).add_mem (lower_mono h hx) (basis_mem_lower h)
  simpa only [sub_add_cancel] using hh

theorem nf_mem_lower {u v : Word} (h : Wlt u v) : nf u ∈ lower v := by
  induction u using wlt_wf.induction generalizing v with
  | h u ih =>
    rw [nf_eq, normStep]
    split
    · rename_i he
      exact (lower v).sum_mem fun k _ => (lower v).smul_mem _
        (ih _ ((Classical.choice he).term_lt k) (wlt_trans ((Classical.choice he).term_lt k) h))
    · exact basis_mem_lower h

theorem normLin_lower {v : Word} {x : WA} (hx : x ∈ lower v) : normLin x ∈ lower v := by
  have hsub : lower v ≤ (lower v).comap normLin := by
    apply Submodule.span_le.2
    rintro _ ⟨u,hu,rfl⟩
    change normLin (wordBasis u) ∈ lower v
    rw [normLin_wordBasis]
    exact nf_mem_lower hu
  exact hsub hx

theorem lead_nf {v : Word} {x : WA} (hn : IsNormal v) (hx : Leading v x) :
    Leading v (normLin x) := by
  have h := normLin_lower hx
  simpa only [Leading, map_sub, normLin_wordBasis, nf_normal hn] using h

theorem lead_coeff {v : Word} {x : WA} (hx : Leading v x) : coeffLin v x = 1 := by
  have h := coeff_of_lower (not_wlt_self v) hx
  rwa [map_sub, coeff_wordBasis_self, sub_eq_zero] at h

def addE (x : WA) (i : PNat) : WA := ⁅x, wordBasis [e i]⁆

def yPoly (t : YIndex) : WA :=
  match t.1 with
  | i :: j :: l => l.foldl addE ⁅wordBasis [d i], wordBasis [e j]⁆
  | _ => 0

def block (t : YIndex) : Word :=
  match t.1 with
  | i :: l => d i :: l.map e
  | [] => []

theorem lead_pair (i j : PNat) :
    Leading [d i, e j] (⁅wordBasis [d i], wordBasis [e j]⁆ : WA) := by
  have hl : Wlt [e j, d i] [d i, e j] :=
    List.Shortlex.of_lex (by rfl) (List.Lex.rel (e_lt_d j i))
  unfold Leading
  rw [Ring.lie_def, wordBasis_mul, wordBasis_mul]
  have hn := (lower [d i, e j]).neg_mem (basis_mem_lower hl)
  change wordBasis [d i,e j] - wordBasis [e j,d i] - wordBasis [d i,e j] ∈ _
  convert hn using 1 <;> abel

theorem lead_addE {i : PNat} {u : Word} {x : WA} (h : Leading (d i :: u) x) (j : PNat) :
    Leading (d i :: u ++ [e j]) (addE x j) := by
  have hright := lead_mul h (lead_basis [e j])
  have hleft := lead_mul (lead_basis [e j]) h
  have hl : Wlt ([e j] ++ d i :: u) ((d i :: u) ++ [e j]) :=
    List.Shortlex.of_lex (by simp) (List.Lex.rel (e_lt_d j i))
  have hm := lead_mem_lower hl hleft
  unfold Leading at hright ⊢
  rw [addE, Ring.lie_def]
  convert (lower ((d i :: u) ++ [e j])).sub_mem hright hm using 1 <;> abel

theorem lead_fold (i : PNat) (t : List PNat) (u : Word) (x : WA)
    (hx : Leading (d i :: u) x) : Leading (d i :: (u ++ t.map e)) (t.foldl addE x) := by
  induction t generalizing u x with
  | nil => simpa using hx
  | cons j t ih =>
    simpa [List.append_assoc] using ih (u ++ [e j]) (addE x j) (lead_addE hx j)

theorem yPoly_lead (t : YIndex) : Leading (block t) (yPoly t) := by
  rcases t with ⟨l, hl, hs⟩
  rcases l with _ | ⟨i, _ | ⟨j,l⟩⟩
  · simp at hl
  · simp at hl
  · exact lead_fold i l [e j] _ (lead_pair i j)

end

/-! The leading words of products are normal and uniquely encode the factors. -/

noncomputable section

def code (ts : List YIndex) : Word := (ts.map block).flatten

@[simp] theorem code_nil : code [] = [] := rfl

@[simp] theorem code_cons (t : YIndex) (ts : List YIndex) : code (t :: ts) = block t ++ code ts := rfl

def decode : Word → List PNat × List (List PNat)
  | [] => ([], [])
  | a :: w =>
    match ofLex a with
    | Sum.inl i => (i :: (decode w).1, (decode w).2)
    | Sum.inr i => ([], (i :: (decode w).1) :: (decode w).2)

theorem decode_es (l : List PNat) (w : Word) :
    decode (l.map e ++ w) = (l ++ (decode w).1, (decode w).2) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp [decode, e, Sum.inlₗ, ih]

theorem decode_code (ts : List YIndex) : decode (code ts) = ([], ts.map Subtype.val) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨l, hl, hsort⟩
    cases l with
    | nil => simp at hl
    | cons i l =>
      rw [code_cons]
      change decode (d i :: (l.map e ++ code ts)) = ([], (i :: l) :: ts.map Subtype.val)
      simp [decode, d, Sum.inrₗ, decode_es, ih]

theorem code_injective : Function.Injective code := by
  intro ts us h
  have hh := congrArg (fun x => (decode x).2) h
  simp only [decode_code] at hh
  exact (List.map_injective_iff.2 Subtype.val_injective) hh

private theorem block_chain (t : YIndex) : (block t).IsChain (fun a b => ¬bad a b) := by
  rcases t with ⟨l, hl, hs⟩
  cases l with
  | nil => simp at hl
  | cons i l =>
    change (d i :: l.map e).IsChain (fun a b => ¬bad a b)
    rw [List.pairwise_cons] at hs
    apply List.IsChain.cons
    · apply List.Pairwise.isChain
      rw [List.pairwise_map]
      exact hs.2.imp (fun h => not_lt_of_ge h)
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hx)
      exact not_lt_of_ge (hs.1 _ hj)

private theorem block_last (t : YIndex) {a : Letter} (ha : a ∈ (block t).getLast?) :
    ∃ i, a = e i := by
  rcases t with ⟨l, hl, hs⟩
  rcases l with _ | ⟨i, _ | ⟨j,l⟩⟩
  · simp at hl
  · simp at hl
  · change a ∈ (d i :: (j :: l).map e).getLast? at ha
    have hm : a ∈ (j :: l).map e :=
      List.mem_of_mem_getLast? (by simpa only [List.map_cons, List.getLast?_cons_cons] using ha)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
    exact ⟨k, rfl⟩

private theorem code_head (ts : List YIndex) {a : Letter} (ha : a ∈ (code ts).head?) :
    ∃ i, a = d i := by
  cases ts with
  | nil => simp at ha
  | cons t ts =>
    rcases t with ⟨l, hl, hs⟩
    cases l with
    | nil => simp at hl
    | cons i l =>
      change a ∈ (d i :: (l.map e ++ code ts)).head? at ha
      have hh : d i = a := by simpa using ha
      exact ⟨i, hh.symm⟩

theorem code_normal (ts : List YIndex) : IsNormal (code ts) := by
  have hc : (code ts).IsChain (fun a b => ¬bad a b) := by
    induction ts with
    | nil => exact List.IsChain.nil
    | cons t ts ih =>
      rw [code_cons]
      apply (block_chain t).append ih
      intro a ha b hb
      obtain ⟨i, rfl⟩ := block_last t ha
      obtain ⟨j, rfl⟩ := code_head ts hb
      exact bad_ed i j
  intro hn
  obtain ⟨o⟩ := hn
  exact List.isChain_iff_forall_rel_of_append_cons_cons.mp hc o.eq o.bad_pair

abbrev GenAlg := MonoidAlgebra ℝ (FreeMonoid YIndex)
def yMult : FreeMonoid YIndex →* WA := FreeMonoid.lift yPoly
def yAlg : GenAlg →ₐ[ℝ] WA := MonoidAlgebra.lift ℝ WA (FreeMonoid YIndex) yMult

@[simp] theorem yMult_cons (t : YIndex) (ts : List YIndex) :
    yMult (FreeMonoid.ofList (t :: ts)) = yPoly t * yMult (FreeMonoid.ofList ts) := by
  change yMult (FreeMonoid.of t * FreeMonoid.ofList ts) = _
  rw [map_mul]
  simp [yMult]

theorem yMult_lead (ts : List YIndex) : Leading (code ts) (yMult (FreeMonoid.ofList ts)) := by
  induction ts with
  | nil =>
    change Leading [] (yMult 1)
    rw [map_one, ← wordBasis_nil]
    exact lead_basis _
  | cons t ts ih =>
    rw [yMult_cons, code_cons]
    exact lead_mul (yPoly_lead t) ih

theorem wlt_total {u v : Word} (h : u ≠ v) : Wlt u v ∨ Wlt v u := by
  by_contra! H
  exact h (Std.Trichotomous.trichotomous (r := List.Shortlex (· < ·)) u v H.1 H.2)

private theorem exists_word_max {β : Type*} (s : Finset β) (g : β → Word) (hs : s.Nonempty) :
    ∃ b ∈ s, ∀ b' ∈ s, ¬Wlt (g b) (g b') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · exact ⟨a, by simp, by simpa using not_wlt_self (g a)⟩
    obtain ⟨b,hb,hmax⟩ := ih h
    by_cases hab : Wlt (g b) (g a)
    · refine ⟨a, Finset.mem_insert_self .., ?_⟩
      intro v hv hv'
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact not_wlt_self _ hv'
      · exact hmax _ hv (wlt_trans hab hv')
    · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hab
      · exact hmax _ hv

theorem yAlg_model_injective : Function.Injective (toModel.comp yAlg) := by
  classical
  apply (LinearMap.ker_eq_bot (f := (toModel.comp yAlg).toLinearMap)).1
  rw [LinearMap.ker_eq_bot']
  intro z hz
  change toModel (yAlg z) = 0 at hz
  have hzN := normLin_kills ((toModel_zero_iff _).1 hz)
  by_contra hne
  have hc : z.coeff ≠ 0 := by
    intro h
    exact hne (MonoidAlgebra.coeff_injective (by simpa using h))
  let enc (t : FreeMonoid YIndex) := code (FreeMonoid.toList t)
  obtain ⟨t, ht, hmax⟩ := exists_word_max z.coeff.support enc (Finsupp.support_nonempty_iff.2 hc)
  let K := (coeffLin (enc t)).comp (normLin.comp yAlg.toLinearMap)
  have hx := congrArg K (MonoidAlgebra.sum_coeff_single z)
  change K (z.coeff.sum MonoidAlgebra.single) = K z at hx
  rw [Finsupp.sum, map_sum] at hx
  have eval (t' : FreeMonoid YIndex) :
      K (MonoidAlgebra.single t' (z.coeff t')) =
        z.coeff t' * coeffLin (enc t) (normLin (yMult t')) := by
    simp [K, yAlg, MonoidAlgebra.lift_single, smul_eq_mul]
  simp only [eval] at hx
  have hkt : K z = 0 := by simp [K, hzN]
  rw [hkt] at hx
  have hlead (t' : FreeMonoid YIndex) : Leading (enc t') (normLin (yMult t')) := by
    apply lead_nf (code_normal _)
    simpa [enc] using yMult_lead (FreeMonoid.toList t')
  have other (t' : FreeMonoid YIndex) (ht' : t' ∈ z.coeff.support) (hne : t' ≠ t) :
      z.coeff t' * coeffLin (enc t) (normLin (yMult t')) = 0 := by
    have hcode : enc t' ≠ enc t := fun h => hne (FreeMonoid.toList.injective (code_injective h))
    rcases wlt_total hcode with h | h
    · have hh := coeff_of_lower (not_wlt_self (enc t)) (lead_mem_lower h (hlead t'))
      rw [hh, mul_zero]
    · exact (hmax t' ht' h).elim
  rw [Finset.sum_eq_single t other (fun hn => (hn ht).elim), lead_coeff (hlead t), mul_one] at hx
  exact (Finsupp.mem_support_iff.1 ht) hx

end

/-! Construct the ambient representation and separate the commuting part. -/

noncomputable section

open OMA.S_mo_464808

private theorem model_DD (i j : PNat) :
    (⁅toModel (wordBasis [d i]), toModel (wordBasis [d j])⁆ : Model) = 0 := by
  rw [Ring.lie_def, ← map_mul, ← map_mul, wordBasis_mul, wordBasis_mul, sub_eq_zero]
  simp only [List.singleton_append]
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [rhs_dd] using (model_rule (d j) (d i) ((bad_dd ..).2 h)).symm
  · rfl
  · simpa only [rhs_dd] using model_rule (d i) (d j) ((bad_dd ..).2 h)

private theorem model_EE (i j : PNat) :
    (⁅toModel (wordBasis [e i]), toModel (wordBasis [e j])⁆ : Model) = 0 := by
  rw [Ring.lie_def, ← map_mul, ← map_mul, wordBasis_mul, wordBasis_mul, sub_eq_zero]
  simp only [List.singleton_append]
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [rhs_ee] using (model_rule (e j) (e i) ((bad_ee ..).2 h)).symm
  · rfl
  · simpa only [rhs_ee] using model_rule (e i) (e j) ((bad_ee ..).2 h)

private theorem model_DE_lt {i j : PNat} (h : i < j) :
    (⁅toModel (wordBasis [d i]), toModel (wordBasis [e j])⁆ : Model) =
     ⁅toModel (wordBasis [d j]), toModel (wordBasis [e i])⁆ := by
  rw [Ring.lie_def, Ring.lie_def, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  simp only [wordBasis_mul, List.singleton_append]
  have he := model_rule (d j) (e i) ((bad_de ..).2 h)
  rw [rhs_de, map_sub, map_add] at he
  rw [he]
  abel

private theorem model_DE (i j : PNat) :
    (⁅toModel (wordBasis [d i]), toModel (wordBasis [e j])⁆ : Model) =
     ⁅toModel (wordBasis [d j]), toModel (wordBasis [e i])⁆ := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact model_DE_lt h
  · rfl
  · exact (model_DE_lt h).symm

def ambientModelFree : AmbientFree →ₗ⁅ℝ⁆ Model :=
  FreeLieAlgebra.lift ℝ (fun
    | Sum.inl i => toModel (wordBasis [d i])
    | Sum.inr i => toModel (wordBasis [e i]))

theorem model_ambientIdeal : ambientIdeal ≤ ambientModelFree.ker := by
  rw [ambientIdeal, LieSubmodule.lieSpan_le]
  intro x hx
  change ambientModelFree x = 0
  rcases hx with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
  · simpa only [LieHom.map_lie, ambientModelFree, D, FreeLieAlgebra.lift_of_apply] using model_DD i j
  · simpa only [LieHom.map_lie, ambientModelFree, E, FreeLieAlgebra.lift_of_apply] using model_EE i j
  · simp only [map_sub, LieHom.map_lie, ambientModelFree, D, E, FreeLieAlgebra.lift_of_apply,
      sub_eq_zero]
    exact model_DE i j

def ambientModel : Ambient →ₗ⁅ℝ⁆ Model :=
  descend ambientIdeal ambientModelFree model_ambientIdeal

@[simp] theorem theta_E (i : PNat) : theta (hE i) = gE i := sub_E i
@[simp] theorem theta_F (i j : PNat) : theta (hF i j) = ⁅gD i, gE j⁆ := sub_F i j

@[simp] theorem ambientModel_D (i : PNat) : ambientModel (gD i) = toModel (wordBasis [d i]) := by
  simp [ambientModel, ambientModelFree, D]

@[simp] theorem ambientModel_E (i : PNat) : ambientModel (gE i) = toModel (wordBasis [e i]) := by
  simp [ambientModel, ambientModelFree, E]

private theorem yRaw_reverse_append (p q : PNat) (l : List PNat) :
    yRaw (l.reverse ++ [p,q]) =
      l.foldl (fun x i => ⁅x,hE i⁆) (hF p q) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
    rw [yRaw_cons i (by simp), ih, List.foldl_append]
    rfl

theorem eval_yH (t : YIndex) : ambientModel (theta (yH t)) = toModel (yPoly t) := by
  rcases t with ⟨l, hl, hs⟩
  rcases l with _ | ⟨p, _ | ⟨q,l⟩⟩
  · simp at hl
  · simp at hl
  · have hperm : (p :: q :: l).reverse.Perm (l.reverse ++ [p,q]) := by
      simpa [List.reverse_cons, List.append_assoc] using (List.Perm.swap p q []).append_left l.reverse
    have hf (l : List PNat) (a : HSub) (b : WA) (h : ambientModel (theta a) = toModel b) :
        ambientModel (theta (l.foldl (fun x i => ⁅x,hE i⁆) a)) =
          toModel (l.foldl addE b) := by
      induction l generalizing a b with
      | nil => exact h
      | cons i l ih =>
        apply ih
        rw [LieHom.map_lie, LieHom.map_lie, h, theta_E, ambientModel_E, addE]
        exact (toModel.toLieHom.map_lie b (wordBasis [e i])).symm
    change ambientModel (theta (yRaw (p :: q :: l).reverse)) =
      toModel (l.foldl addE ⁅wordBasis [d p], wordBasis [e q]⁆)
    rw [yRaw_perm hperm, yRaw_reverse_append]
    apply hf
    rw [theta_F, LieHom.map_lie, ambientModel_D, ambientModel_E]
    exact (toModel.toLieHom.map_lie (wordBasis [d p]) (wordBasis [e q])).symm

def embedFreeAssoc : FreeAlgebra ℝ YIndex →ₐ[ℝ] Model :=
  (toModel.comp yAlg).comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom

theorem embedFreeAssoc_of (i : YIndex) : embedFreeAssoc (FreeAlgebra.ι ℝ i) = toModel (yPoly i) := by
  change toModel (yAlg ((FreeAlgebra.lift ℝ
    (fun i : YIndex => MonoidAlgebra.of ℝ (FreeMonoid YIndex) (FreeMonoid.of i)))
    (FreeAlgebra.ι ℝ i))) = _
  simp [yAlg, yMult]

theorem theta_y_injective : Function.Injective (theta.comp yLift) := by
  let f : FL YIndex →ₗ⁅ℝ⁆ FreeAlgebra ℝ YIndex :=
    FreeLieAlgebra.lift ℝ (FreeAlgebra.ι ℝ)
  have he : ambientModel.comp (theta.comp yLift) = embedFreeAssoc.toLieHom.comp f := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simpa [LieHom.comp_apply, f, yLift, embedFreeAssoc_of] using eval_yH i
  have hinj : Function.Injective embedFreeAssoc :=
    yAlg_model_injective.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  intro x y h
  have h' := congrArg ambientModel h
  change (ambientModel.comp (theta.comp yLift)) x = (ambientModel.comp (theta.comp yLift)) y at h'
  rw [he] at h'
  exact associative_free_injective (hinj h')

abbrev EPolynomial := MvPolynomial PNat ℝ

def epsProjectFree : AmbientFree →ₗ⁅ℝ⁆ EPolynomial :=
  FreeLieAlgebra.lift ℝ (fun
    | Sum.inl _ => 0
    | Sum.inr i => MvPolynomial.X i)

theorem epsProject_ambientIdeal : ambientIdeal ≤ epsProjectFree.ker := by
  rw [ambientIdeal, LieSubmodule.lieSpan_le]
  intro x hx
  change epsProjectFree x = 0
  rcases hx with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ <;>
    simp [epsProjectFree, D, E, LieHom.map_lie, Ring.lie_def, mul_comm]

def epsProject : Ambient →ₗ⁅ℝ⁆ EPolynomial :=
  descend ambientIdeal epsProjectFree epsProject_ambientIdeal

@[simp] theorem epsProject_E (i : PNat) : epsProject (gE i) = MvPolynomial.X i := by
  simp [epsProject, epsProjectFree, E]

@[simp] theorem epsProject_F (i j : PNat) : epsProject (theta (hF i j)) = 0 := by
  simp [theta_F, LieHom.map_lie, Ring.lie_def, mul_comm]

theorem epsProject_yLift (x : FL YIndex) : epsProject (theta (yLift x)) = 0 := by
  have he : epsProject.comp (theta.comp yLift) = 0 := by
    apply FreeLieAlgebra.hom_ext
    intro t
    simp only [LieHom.comp_apply, yLift, FreeLieAlgebra.lift_of_apply, LieHom.zero_apply]
    change epsProject (theta (yRaw t.1.reverse)) = 0
    rcases t.1.reverse with _ | ⟨i, _ | ⟨j, _ | ⟨k,l⟩⟩⟩
    · simp [yRaw]
    · simp [yRaw]
    · exact epsProject_F i j
    · simp [yRaw, LieHom.map_lie, Ring.lie_def, mul_comm]
  exact LieHom.congr_fun he x

theorem epsProject_epsLin (x : PNat →₀ ℝ) :
    epsProject (theta (epsLin x)) = Finsupp.linearCombination ℝ MvPolynomial.X x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i r =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, epsLin_single,
      theta_E, epsProject_E]
    simp

theorem theta_injective : Function.Injective theta := by
  apply (LieHom.ker_eq_bot theta).mp
  apply le_antisymm ?_ bot_le
  intro x hx
  change theta x = 0 at hx
  obtain ⟨a, b, rfl⟩ := h_decompose x
  rw [map_add] at hx
  have hp := congrArg epsProject hx
  rw [map_add, epsProject_yLift, zero_add, map_zero, epsProject_epsLin] at hp
  have hb : b = 0 := (MvPolynomial.linearIndependent_X PNat ℝ) (by simpa using hp)
  subst b
  simp only [map_zero, add_zero] at hx ⊢
  have hzero : a = 0 := theta_y_injective (by simpa using hx)
  simp [hzero]

end

end OMA.MO464808

open OMA.MO464808

theorem OMA.solution : type_of% @OMA.S_mo_464808.main := by
  change ISub = OMA.S_mo_464808.substitution.ker
  apply le_antisymm isub_le_ker
  intro x hx
  apply (quo_eq_zero ISub x).1
  apply theta_injective
  rw [map_zero, theta, descend_quo]
  exact hx
