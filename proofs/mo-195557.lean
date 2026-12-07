import OMAStatements.S_mo_195557

-- Problem: mo-195557 (free effective resistance on Cayley graph word balls)


namespace MO195557
open OMA.S_mo_195557 Filter
open scoped Classical

section gen
variable {G : Type} [Group G]

noncomputable def netHom (v : G) : Current G →+ ℝ :=
  Finsupp.liftAddHom (fun p : G × G => if p.1 = v then AddMonoidHom.id ℝ else 0)

lemma net_eq (f : Current G) (v : G) : net f v = netHom v f := by
  classical
  unfold net netHom
  rw [Finsupp.liftAddHom_apply]
  apply Finsupp.sum_congr
  intro p _
  by_cases h : p.1 = v <;> simp [h]

lemma netHom_single (v : G) (p : G × G) (c : ℝ) :
    netHom v (Finsupp.single p c) = if p.1 = v then c else 0 := by
  classical
  unfold netHom
  rw [Finsupp.liftAddHom_apply_single]
  by_cases h : p.1 = v <;> simp [h]

/-- The current of a family of oriented edges with coefficients. -/
noncomputable def cur {ι : Type} [Fintype ι] (p : ι → G × G) (θ : ι → ℝ) : Current G :=
  ∑ i, (Finsupp.single (p i) (θ i) - Finsupp.single (p i).swap (θ i))

lemma cur_apply {ι : Type} [Fintype ι] (p : ι → G × G) (θ : ι → ℝ) (q : G × G) :
    cur p θ q = ∑ i, ((if p i = q then θ i else 0) - (if (p i).swap = q then θ i else 0)) := by
  classical
  unfold cur
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finsupp.single_apply]

lemma cur_antisymm {ι : Type} [Fintype ι] (p : ι → G × G) (θ : ι → ℝ) (x y : G) :
    cur p θ (x, y) = - cur p θ (y, x) := by
  classical
  rw [cur_apply, cur_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk]
  split_ifs <;> ring

lemma cur_support {ι : Type} [Fintype ι] (p : ι → G × G) (θ : ι → ℝ) (q : G × G)
    (hq : q ∈ (cur p θ).support) : ∃ i, p i = q ∨ (p i).swap = q := by
  classical
  rw [Finsupp.mem_support_iff, cur_apply] at hq
  by_contra hcon
  push Not at hcon
  apply hq
  apply Finset.sum_eq_zero
  intro i _
  simp [hcon i]

lemma net_cur {ι : Type} [Fintype ι] (p : ι → G × G) (θ : ι → ℝ) (v : G) :
    net (cur p θ) v = ∑ i, θ i * ((if (p i).1 = v then 1 else 0) - (if (p i).2 = v then 1 else 0)) := by
  classical
  rw [net_eq, cur, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub, netHom_single, netHom_single]
  simp only [Prod.fst_swap]
  by_cases h1 : (p i).1 = v <;> by_cases h2 : (p i).2 = v <;> simp [h1, h2]

lemma energy_cur {ι : Type} [Fintype ι] (p : ι → G × G) (θ : ι → ℝ)
    (hinj : Function.Injective p) (hrev : ∀ i j, p i ≠ (p j).swap) :
    energy (cur p θ) = ∑ i, (θ i) ^ 2 := by
  classical
  let keys : Finset (G × G) := Finset.univ.image p ∪ Finset.univ.image (fun i => (p i).swap)
  have hsupp : (cur p θ).support ⊆ keys := by
    intro q hq
    obtain ⟨i, hi⟩ := cur_support p θ q hq
    rcases hi with hi | hi
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hval1 : ∀ i, cur p θ (p i) = θ i := by
    intro i
    rw [cur_apply, Finset.sum_eq_single i]
    · have : ¬ (p i).swap = p i := fun h => hrev i i h.symm
      simp [this]
    · intro j _ hji
      have h1 : ¬ p j = p i := fun h => hji (hinj h)
      have h2 : ¬ (p j).swap = p i := fun h => hrev i j h.symm
      simp [h1, h2]
    · simp
  have hval2 : ∀ i, cur p θ (p i).swap = - θ i := by
    intro i
    have := cur_antisymm p θ (p i).2 (p i).1
    have h' : ((p i).2, (p i).1) = (p i).swap := rfl
    have h'' : ((p i).1, (p i).2) = p i := rfl
    rw [h', h'', hval1] at this
    exact this
  have hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image (fun i => (p i).swap)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq2
    exact hrev i j hj.symm
  unfold energy
  rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro _ _; simp)]
  rw [Finset.sum_union hdisj, Finset.sum_image (fun i _ j _ h => hinj h),
    Finset.sum_image (fun i _ j _ h => hinj (by simpa using congrArg Prod.swap h))]
  simp only [hval1, hval2, neg_sq]
  ring

lemma energy_nonneg (f : Current G) : 0 ≤ energy f := by
  unfold energy
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma energies_bdd (S : Finset G) (x y : G) (allow : Current G → Prop) :
    BddBelow (energies S x y allow) := by
  refine ⟨0, ?_⟩
  rintro t ⟨f, -, -, rfl⟩
  exact energy_nonneg f

lemma unitFlow_cur {ι : Type} [Fintype ι] (S : Finset G) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (p : ι → G × G) (θ : ι → ℝ) (hS : ∀ i, (p i).1⁻¹ * (p i).2 ∈ S) (x y : G)
    (hnet : ∀ v, ∑ i, θ i * ((if (p i).1 = v then 1 else 0) - (if (p i).2 = v then 1 else 0)) =
      (if v = x then (1:ℝ) else 0) - (if v = y then 1 else 0)) :
    unitFlow S x y (cur p θ) := by
  unfold unitFlow
  refine ⟨fun a b => cur_antisymm p θ a b, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := cur_support p θ e he
    rcases hi with hi | hi
    · rw [← hi]; exact hS i
    · rw [← hi]
      have := hSinv _ (hS i)
      simpa [mul_inv_rev] using this
  · intro v
    rw [net_cur, hnet v]

theorem freeR_le_of_abstract {E V : Type} [Fintype E] [Fintype V]
    (S : Finset G) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (tl hd : E → V) (j : V → G)
    (hj : Function.Injective j) (hS : ∀ e, (j (tl e))⁻¹ * j (hd e) ∈ S)
    (hE : ∀ e e', tl e = tl e' → hd e = hd e' → e = e')
    (hrev : ∀ e e', ¬ (tl e = hd e' ∧ hd e = tl e'))
    (θ : E → ℝ) (x0 y0 : V)
    (hθ : ∀ v, ∑ e, θ e * ((if tl e = v then (1:ℝ) else 0) - (if hd e = v then 1 else 0)) =
      (if x0 = v then (1:ℝ) else 0) - (if y0 = v then 1 else 0)) :
    freeR S (j x0) (j y0) ≤ ∑ e, (θ e) ^ 2 := by
  let p : E → G × G := fun e => (j (tl e), j (hd e))
  have hflow : unitFlow S (j x0) (j y0) (cur p θ) := by
    apply unitFlow_cur S hSinv p θ hS
    intro v
    by_cases hv : ∃ w, j w = v
    · obtain ⟨w, rfl⟩ := hv
      have := hθ w
      simp only [p, hj.eq_iff]
      rw [this]
      by_cases h1 : x0 = w <;> by_cases h2 : y0 = w <;> simp [h1, h2, eq_comm]
    · push Not at hv
      have h1 : ∀ e, ¬ j (tl e) = v := fun e => hv _
      have h2 : ∀ e, ¬ j (hd e) = v := fun e => hv _
      simp [p, h1, h2, (hv x0).symm, (hv y0).symm, Ne.symm (hv x0), Ne.symm (hv y0)]
  have hinj : Function.Injective p := by
    intro e e' h
    simp only [p, Prod.mk.injEq] at h
    exact hE e e' (hj h.1) (hj h.2)
  have hr : ∀ e e', p e ≠ (p e').swap := by
    intro e e' h
    simp only [p, Prod.swap_prod_mk, Prod.mk.injEq] at h
    exact hrev e e' ⟨hj h.1, hj h.2⟩
  have hen := energy_cur p θ hinj hr
  unfold freeR
  rw [← hen]
  exact csInf_le (energies_bdd _ _ _ _) ⟨cur p θ, hflow, trivial, rfl⟩

lemma ball_succ (S : Finset G) (k : ℕ) :
    ball S (k + 1) = ball S k ∪ (ball S k).biUnion (fun x => S.image (x * ·)) := by
  simp only [ball]

lemma ball_mono (S : Finset G) {k m : ℕ} (h : k ≤ m) : ball S k ⊆ ball S m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [ball_succ]; exact Finset.subset_union_left)

lemma finset_in_ball (S : Finset G) (hS : ∀ x, ∃ r, x ∈ ball S r) (T : Finset G) :
    ∃ R, ∀ g ∈ T, g ∈ ball S R := by
  choose r hr using hS
  refine ⟨T.sup r, fun g hg => ball_mono S (Finset.le_sup hg) (hr g)⟩

theorem part1 : ∀ (G : Type) [Group G] (S : Finset G) (x y : G),
      marking S → (∃ f, unitFlow S x y f) →
      Tendsto (finiteR S x y) atTop (nhds (freeR S x y)) := by
  intro G _ S x y hm hex
  have hball := hm.2.2
  have hne : (energies S x y (fun _ => True)).Nonempty := by
    obtain ⟨f, hf⟩ := hex; exact ⟨_, f, hf, trivial, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : sInf (energies S x y (fun _ => True)) < freeR S x y + ε := by
    unfold freeR; linarith
  obtain ⟨t, ⟨f, hf, -, rfl⟩, hft⟩ := exists_lt_of_csInf_lt hne hlt
  let T : Finset G := f.support.image Prod.fst ∪ f.support.image Prod.snd
  obtain ⟨R, hR⟩ := finset_in_ball S hball T
  refine ⟨R, fun n hn => ?_⟩
  have hfits : fits f (ball S n) := by
    intro e he
    exact ⟨ball_mono S hn (hR _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))),
      ball_mono S hn (hR _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))⟩
  have hmem : energy f ∈ energies S x y (fun f => fits f (ball S n)) := ⟨f, hf, hfits, rfl⟩
  have hup : finiteR S x y n ≤ energy f := csInf_le (energies_bdd _ _ _ _) hmem
  have hlow : freeR S x y ≤ finiteR S x y n := by
    unfold freeR finiteR
    apply csInf_le_csInf (energies_bdd _ _ _ _) ⟨_, hmem⟩
    rintro t ⟨g, hg, -, rfl⟩
    exact ⟨g, hg, trivial, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end gen
end MO195557
open scoped InnerProductSpace
namespace FosterAux

theorem foster {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (tl hd : E → V) :
    ∃ θ : E → E → ℝ,
      (∀ e v, ∑ e', θ e e' * ((if tl e' = v then (1:ℝ) else 0) - (if hd e' = v then 1 else 0)) =
          (if tl e = v then (1:ℝ) else 0) - (if hd e = v then 1 else 0)) ∧
      ∑ e, ∑ e', (θ e e') ^ 2 ≤ (Fintype.card V : ℝ) := by
  set c : E → V → ℝ := fun e' v => (if tl e' = v then (1:ℝ) else 0) - (if hd e' = v then 1 else 0)
    with hc
  let D : EuclideanSpace ℝ E →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun θ v => ∑ e', θ e' * c e' v
      map_add' := by
        intro x y; funext v; simp [WithLp.ofLp_add, Finset.sum_add_distrib, add_mul]
      map_smul' := by
        intro r x; funext v; simp [WithLp.ofLp_smul, Finset.mul_sum, mul_assoc] }
  let Z := LinearMap.ker D
  let P : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E := Zᗮ.starProjection
  let b := EuclideanSpace.basisFun E ℝ
  refine ⟨fun e e' => P (b e) e', ?_, ?_⟩
  · intro e v
    have hmem : b e - P (b e) ∈ Z := by
      have := Zᗮ.sub_starProjection_mem_orthogonal (b e)
      rwa [Submodule.orthogonal_orthogonal] at this
    have h1 : D (b e - P (b e)) = 0 := hmem
    have h2 : D (P (b e)) v = D (b e) v := by
      rw [map_sub] at h1
      have := congrFun h1 v
      simp only [Pi.sub_apply, Pi.zero_apply] at this
      linarith
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk] at h2
    rw [h2]
    simp [b, EuclideanSpace.basisFun_apply, c, Pi.single_apply]
  · -- trace argument
    have hproj : LinearMap.IsProj Zᗮ (P : EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ E) := by
      constructor
      · intro x; exact Zᗮ.starProjection_apply_mem x
      · intro x hx; exact Submodule.starProjection_eq_self_iff.mpr hx
    have htr := hproj.trace
    rw [LinearMap.trace_eq_sum_inner _ b] at htr
    have hsq : ∀ e, ∑ e', (P (b e) e') ^ 2 = ⟪b e, (P : EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ E) (b e)⟫_ℝ := by
      intro e
      have hidem : P (P (b e)) = P (b e) :=
        Submodule.starProjection_eq_self_iff.mpr (Zᗮ.starProjection_apply_mem _)
      have : ⟪b e, P (b e)⟫_ℝ = ⟪P (b e), P (b e)⟫_ℝ := by
        rw [Submodule.inner_starProjection_left_eq_right, hidem]
      simp only [ContinuousLinearMap.coe_coe]
      rw [this, PiLp.inner_apply]
      simp [sq]
    simp_rw [hsq]
    rw [htr]
    have hfr : Module.finrank ℝ Z + Module.finrank ℝ (Zᗮ) = Module.finrank ℝ (EuclideanSpace ℝ E) :=
      Submodule.finrank_add_finrank_orthogonal Z
    have hrn : Module.finrank ℝ (LinearMap.range D) + Module.finrank ℝ Z =
        Module.finrank ℝ (EuclideanSpace ℝ E) := LinearMap.finrank_range_add_finrank_ker D
    have hle : Module.finrank ℝ (LinearMap.range D) ≤ Fintype.card V := by
      have := Submodule.finrank_le (LinearMap.range D)
      simpa using this
    have : Module.finrank ℝ (Zᗮ) ≤ Fintype.card V := by
      have : Module.finrank ℝ (Zᗮ) = Module.finrank ℝ (LinearMap.range D) := by omega
      omega
    exact_mod_cast this

end FosterAux
namespace MO195557S

def eps (s : Bool) : ℤ := if s then 1 else -1

def lact (l : Fin 2 × Bool) (v : ℤ × ℤ) : ℤ × ℤ :=
  if l.1 = 0 then (v.1 + 2 * eps l.2 * v.2, v.2) else (v.1, v.2 + 2 * eps l.2 * v.1)

def act (L : List (Fin 2 × Bool)) (v : ℤ × ℤ) : ℤ × ℤ := L.foldr lact v

def Pp (l : Fin 2 × Bool) (v : ℤ × ℤ) : Prop :=
  if l.1 = 0 then v.2 ^ 2 < v.1 ^ 2 ∧ 1 ≤ v.2 ^ 2 ∧ 0 < eps l.2 * v.1 * v.2
  else v.1 ^ 2 < v.2 ^ 2 ∧ 1 ≤ v.1 ^ 2 ∧ 0 < eps l.2 * v.1 * v.2

def v0 (i : Fin 2) : ℤ × ℤ := if i = 0 then (0, 1) else (1, 0)

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma step (l l' : Fin 2 × Bool) (w : ℤ × ℤ) (hw : Pp l' w) (hred : l'.1 = l.1 → l'.2 = l.2) :
    Pp l (lact l w) := by
  obtain ⟨i, s⟩ := l
  obtain ⟨i', s'⟩ := l'
  obtain ⟨x, y⟩ := w
  simp only at hred
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases i' with rfl | rfl <;>
    cases s <;> cases s' <;> simp [Pp, lact, eps] at hw hred ⊢ <;>
    obtain ⟨h1, h2, h3⟩ := hw <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]

lemma base (l : Fin 2 × Bool) : Pp l (lact l (v0 l.1)) := by
  obtain ⟨i, s⟩ := l
  rcases fin2_cases i with rfl | rfl <;> cases s <;> simp [Pp, lact, eps, v0]

lemma main_inv (l : Fin 2 × Bool) (L : List (Fin 2 × Bool))
    (hL : FreeGroup.IsReduced (l :: L)) :
    Pp l (act (l :: L) (v0 ((l :: L).getLast (List.cons_ne_nil _ _)).1)) := by
  induction L generalizing l with
  | nil => exact base l
  | cons l' L ih =>
    rw [FreeGroup.isReduced_cons_cons] at hL
    have := ih l' hL.2
    have hlast : (l :: l' :: L).getLast (List.cons_ne_nil _ _) =
        (l' :: L).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
    rw [hlast]
    exact step l l' _ this (fun h => (hL.1 h.symm).symm)

lemma lact_bound (l : Fin 2 × Bool) (v : ℤ × ℤ) (B : ℤ) (h1 : |v.1| ≤ B) (h2 : |v.2| ≤ B) :
    |(lact l v).1| ≤ 3 * B ∧ |(lact l v).2| ≤ 3 * B := by
  obtain ⟨i, s⟩ := l
  have hB : 0 ≤ B := le_trans (abs_nonneg _) h1
  have he : |eps s| = 1 := by cases s <;> simp [eps]
  rcases fin2_cases i with rfl | rfl <;> simp only [lact, if_true, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, if_false] <;> constructor
  all_goals first
    | linarith
    | (calc _ ≤ |v.1| + |2 * eps s * v.2| := abs_add_le _ _
        _ ≤ 3 * B := by rw [abs_mul, abs_mul, he]; norm_num; linarith)
    | (calc _ ≤ |v.2| + |2 * eps s * v.1| := abs_add_le _ _
        _ ≤ 3 * B := by rw [abs_mul, abs_mul, he]; norm_num; linarith)

lemma act_bound (L : List (Fin 2 × Bool)) (v : ℤ × ℤ) (h1 : |v.1| ≤ 1) (h2 : |v.2| ≤ 1) :
    |(act L v).1| ≤ 3 ^ L.length ∧ |(act L v).2| ≤ 3 ^ L.length := by
  induction L with
  | nil => simpa [act] using ⟨h1, h2⟩
  | cons l L ih =>
    have := lact_bound l (act L v) _ ih.1 ih.2
    simp only [act, List.foldr_cons, List.length_cons, pow_succ] at this ⊢
    constructor <;> linarith [this.1, this.2]

lemma not_v0 (l : Fin 2 × Bool) (w : ℤ × ℤ) (hw : Pp l w) (i : Fin 2) : w ≠ v0 i := by
  rintro rfl
  obtain ⟨j, s⟩ := l
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [Pp, v0] at hw


open Matrix

abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod n)

def mA (n : ℕ) : SL n := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two]⟩
def mB (n : ℕ) : SL n := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

def mAi (n : ℕ) : SL n := ⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two]⟩
def mBi (n : ℕ) : SL n := ⟨!![1, 0; -2, 1], by simp [Matrix.det_fin_two]⟩

lemma mA_inv (n : ℕ) : (mA n)⁻¹ = mAi n := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;> simp [mA, mAi, Matrix.adjugate_fin_two]

lemma mB_inv (n : ℕ) : (mB n)⁻¹ = mBi n := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;> simp [mB, mBi, Matrix.adjugate_fin_two]

abbrev H (n : ℕ) := SL n × Multiplicative ℤ

def gen (n : ℕ) : Fin 2 → H n := fun i =>
  if i = 0 then (mA n, Multiplicative.ofAdd 1) else (mB n, Multiplicative.ofAdd 1)

def phi (n : ℕ) : FreeGroup (Fin 2) →* H n := FreeGroup.lift (gen n)

def gl (n : ℕ) (l : Fin 2 × Bool) : H n := cond l.2 (gen n l.1) (gen n l.1)⁻¹

def vec (n : ℕ) (v : ℤ × ℤ) : Fin 2 → ZMod n := ![(v.1 : ZMod n), (v.2 : ZMod n)]

lemma gl_mulVec (n : ℕ) (l : Fin 2 × Bool) (v : ℤ × ℤ) :
    ((gl n l).1 : Matrix (Fin 2) (Fin 2) (ZMod n)) *ᵥ vec n v = vec n (lact l v) := by
  obtain ⟨i, s⟩ := l
  rcases fin2_cases i with rfl | rfl <;> cases s <;>
    simp only [gl, gen, Prod.fst_inv, mA_inv, mB_inv, cond_true, cond_false, if_true,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false] <;>
    (ext j; fin_cases j <;> simp [mA, mB, mAi, mBi, lact, eps, vec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring)

lemma prod_mulVec (n : ℕ) (L : List (Fin 2 × Bool)) (v : ℤ × ℤ) :
    ((L.map (gl n)).prod.1 : Matrix (Fin 2) (Fin 2) (ZMod n)) *ᵥ vec n v = vec n (act L v) := by
  induction L with
  | nil => simp [act]
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons, Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, ih, gl_mulVec]
    rfl

lemma phi_mk (n : ℕ) (L : List (Fin 2 × Bool)) : phi n (FreeGroup.mk L) = (L.map (gl n)).prod := by
  simp only [phi, FreeGroup.lift_mk]
  rfl

theorem sanov (n : ℕ) (w : FreeGroup (Fin 2)) (hw : w ≠ 1) (hn : 3 ^ w.norm + 1 < (n : ℤ)) :
    (phi n w).1 ≠ 1 := by
  intro h1
  set L := w.toWord with hL
  have hne : L ≠ [] := by rw [hL, Ne, FreeGroup.toWord_eq_nil_iff]; exact hw
  obtain ⟨l, L', hLc⟩ := List.exists_cons_of_ne_nil hne
  have hred : FreeGroup.IsReduced (l :: L') := hLc ▸ FreeGroup.isReduced_toWord
  set i := ((l :: L').getLast (List.cons_ne_nil _ _)).1
  have hP := main_inv l L' hred
  have hwL : w = FreeGroup.mk (l :: L') := by rw [← hLc, hL, FreeGroup.mk_toWord]
  have hmv := prod_mulVec n (l :: L') (v0 i)
  rw [← phi_mk, ← hwL, h1, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hmv
  have hlen : (l :: L').length = w.norm := by rw [← hLc]; rfl
  have hb := act_bound (l :: L') (v0 i) (by unfold v0; split_ifs <;> simp)
    (by unfold v0; split_ifs <;> simp)
  rw [hlen] at hb
  apply not_v0 l _ hP i
  have e1 := congrFun hmv 0
  have e2 := congrFun hmv 1
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e1 e2
  have hv1 : |(v0 i).1| ≤ 1 := by unfold v0; split_ifs <;> simp
  have hv2 : |(v0 i).2| ≤ 1 := by unfold v0; split_ifs <;> simp
  have k1 := Int.eq_zero_of_abs_lt_dvd e1 (by
    calc |(act (l :: L') (v0 i)).1 - (v0 i).1| ≤ |(act (l :: L') (v0 i)).1| + |(v0 i).1| :=
          abs_sub _ _
      _ < n := by linarith [hb.1])
  have k2 := Int.eq_zero_of_abs_lt_dvd e2 (by
    calc |(act (l :: L') (v0 i)).2 - (v0 i).2| ≤ |(act (l :: L') (v0 i)).2| + |(v0 i).2| :=
          abs_sub _ _
      _ < n := by linarith [hb.2])
  exact Prod.ext (by linarith) (by linarith)


lemma head_mul_letter {α : Type} [DecidableEq α] (u : FreeGroup α) (l : α × Bool)
    (h0 : u.toWord ≠ []) (h1 : u.toWord ≠ [(l.1, !l.2)]) :
    (u * FreeGroup.mk [l]).toWord.head? = u.toWord.head? := by
  have hred : FreeGroup.IsReduced u.toWord := FreeGroup.isReduced_toWord
  have hs : FreeGroup.reduce [l] = [l] := FreeGroup.IsReduced.singleton.reduce_eq
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, hs]
  set L := u.toWord with hLdef
  have hsplit := List.dropLast_append_getLast h0
  set L' := L.dropLast
  set m := L.getLast h0
  by_cases hm : m = (l.1, !l.2)
  · have hL'ne : L' ≠ [] := by
      intro h; apply h1; rw [← hsplit, h, hm]; rfl
    have hstep : FreeGroup.Red.Step (L ++ [l]) (L' ++ []) := by
      rw [← hsplit, hm, List.append_assoc]
      have : [(l.1, !l.2)] ++ [l] = (l.1, !l.2) :: (l.1, !(!l.2)) :: [] := by simp
      rw [this]
      exact FreeGroup.Red.Step.not
    rw [FreeGroup.reduce.Step.eq hstep, List.append_nil]
    have hL'red : FreeGroup.IsReduced L' := by
      have h := hred
      rw [← hsplit] at h
      exact List.IsChain.left_of_append h
    rw [hL'red.reduce_eq]
    conv_rhs => rw [← hsplit]
    rw [List.head?_append_of_ne_nil _ hL'ne]
  · have hr2 : FreeGroup.IsReduced (L ++ [l]) := by
      unfold FreeGroup.IsReduced
      apply List.IsChain.append hred (List.isChain_singleton l)
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [List.getLast?_eq_some_getLast h0, Option.mem_def, Option.some.injEq] at hx
      intro h
      by_contra h2
      apply hm
      have hmx : m = x := hx
      rw [hmx]
      ext
      · exact h
      · revert h2; cases x.2 <;> cases l.2 <;> simp
    rw [hr2.reduce_eq, List.head?_append_of_ne_nil _ h0]

open OMA.S_mo_195557 MO195557
open scoped Classical

abbrev GG (n : ℕ) := ↥(phi n).range

noncomputable instance (priority := 2000) instDecGG (n : ℕ) : DecidableEq (GG n) :=
  fun a b => Classical.propDecidable (a = b)

def psi (n : ℕ) : FreeGroup (Fin 2) →* GG n := (phi n).rangeRestrict

def ga (n : ℕ) (i : Fin 2) : GG n := psi n (FreeGroup.of i)

noncomputable def SS (n : ℕ) : Finset (GG n) := {ga n 0, (ga n 0)⁻¹, ga n 1, (ga n 1)⁻¹}

def zc {n : ℕ} (g : GG n) : ℤ := Multiplicative.toAdd (g.1.2)

lemma zc_mul {n : ℕ} (g h : GG n) : zc (g * h) = zc g + zc h := by
  simp [zc]

lemma zc_inv {n : ℕ} (g : GG n) : zc g⁻¹ = - zc g := by
  simp [zc]

lemma zc_one {n : ℕ} : zc (1 : GG n) = 0 := by simp [zc]

lemma zc_ga (n : ℕ) (i : Fin 2) : zc (ga n i) = 1 := by
  show Multiplicative.toAdd ((phi n (FreeGroup.of i)).2) = 1
  rcases fin2_cases i with rfl | rfl <;> simp [phi, gen]

lemma zc_pow {n : ℕ} (g : GG n) (k : ℕ) : zc (g ^ k) = k * zc g := by
  induction k with
  | zero => simp [zc_one]
  | succ k ih => rw [pow_succ, zc_mul, ih]; push_cast; ring

/-- a letter as an element of `GG n`. -/
lemma psi_letter (n : ℕ) (l : Fin 2 × Bool) : psi n (FreeGroup.mk [l]) ∈ SS n := by
  obtain ⟨i, s⟩ := l
  have : FreeGroup.mk [(i, s)] = cond s (FreeGroup.of i) (FreeGroup.of i)⁻¹ := by
    cases s
    · show _ = (FreeGroup.mk [(i, true)])⁻¹
      rw [FreeGroup.inv_mk]; rfl
    · rfl
  rw [this]
  rcases fin2_cases i with rfl | rfl <;> cases s <;> simp [SS, ga, map_inv]

lemma SS_letter (n : ℕ) (t : GG n) (ht : t ∈ SS n) : ∃ l : Fin 2 × Bool, psi n (FreeGroup.mk [l]) = t := by
  simp only [SS, Finset.mem_insert, Finset.mem_singleton] at ht
  have h0 : ∀ i : Fin 2, FreeGroup.mk [(i, true)] = FreeGroup.of i := fun i => rfl
  have h1 : ∀ i : Fin 2, FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
    intro i; show _ = (FreeGroup.mk [(i, true)])⁻¹
    rw [FreeGroup.inv_mk]; rfl
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨(0, true), by rw [h0]; rfl⟩
  · exact ⟨(0, false), by rw [h1, map_inv]; rfl⟩
  · exact ⟨(1, true), by rw [h0]; rfl⟩
  · exact ⟨(1, false), by rw [h1, map_inv]; rfl⟩

lemma norm_letter (l : Fin 2 × Bool) : (FreeGroup.mk [l]).norm = 1 := by
  unfold FreeGroup.norm
  rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq]
  rfl

lemma SS_inv (n : ℕ) : ∀ s ∈ SS n, s⁻¹ ∈ SS n := by
  intro s hs
  simp only [SS, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl <;> simp

lemma zc_SS (n : ℕ) (s : GG n) (hs : s ∈ SS n) : zc s = 1 ∨ zc s = -1 := by
  simp only [SS, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp [zc_inv, zc_ga]

lemma ball_to_word (n : ℕ) (k : ℕ) (x : GG n) (hx : x ∈ ball (SS n) k) :
    ∃ w : FreeGroup (Fin 2), w.norm ≤ k ∧ psi n w = x := by
  induction k generalizing x with
  | zero =>
    have h0 : ball (SS n) 0 = {1} := rfl
    rw [h0, Finset.mem_singleton] at hx
    exact ⟨1, by simp [FreeGroup.norm_one], by rw [hx, map_one]⟩
  | succ k ih =>
    rw [ball_succ, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨w, hw, rfl⟩ := ih x hx
      exact ⟨w, by omega, rfl⟩
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rw [Finset.mem_image] at hxy
      obtain ⟨t, ht, rfl⟩ := hxy
      obtain ⟨w, hw, rfl⟩ := ih y hy
      obtain ⟨l, hl⟩ := SS_letter n t ht
      refine ⟨w * FreeGroup.mk [l], ?_, by rw [map_mul, hl]⟩
      have := FreeGroup.norm_mul_le w (FreeGroup.mk [l])
      rw [norm_letter] at this
      omega

lemma word_in_ball (n : ℕ) (L : List (Fin 2 × Bool)) :
    psi n (FreeGroup.mk L) ∈ ball (SS n) L.length := by
  induction L using List.reverseRecOn with
  | nil =>
    have h0 : ball (SS n) 0 = {1} := rfl
    rw [List.length_nil, h0, Finset.mem_singleton]; rfl
  | append_singleton L l ih =>
    rw [List.length_append, List.length_singleton, ball_succ, Finset.mem_union]
    right
    rw [Finset.mem_biUnion]
    refine ⟨_, ih, ?_⟩
    rw [Finset.mem_image]
    refine ⟨psi n (FreeGroup.mk [l]), psi_letter n l, ?_⟩
    rw [← map_mul, FreeGroup.mul_mk]

lemma psi_surj (n : ℕ) : Function.Surjective (psi n) := (phi n).rangeRestrict_surjective

lemma marking_SS (n : ℕ) : marking (SS n) := by
  refine ⟨?_, SS_inv n, ?_⟩
  · intro h
    rcases zc_SS n 1 h with h' | h' <;> simp [zc_one] at h'
  · intro x
    obtain ⟨w, rfl⟩ := psi_surj n x
    refine ⟨w.toWord.length, ?_⟩
    have := word_in_ball n w.toWord
    rwa [FreeGroup.mk_toWord] at this

/-- injectivity of psi on short words -/
lemma psi_inj (n : ℕ) (u v : FreeGroup (Fin 2)) (h : psi n u = psi n v)
    (hn : 3 ^ (u.norm + v.norm) + 1 < (n : ℤ)) : u = v := by
  by_contra hne
  have h1 : u⁻¹ * v ≠ 1 := by
    intro h'; apply hne; rw [inv_mul_eq_one] at h'; exact h'
  have hle : (u⁻¹ * v).norm ≤ u.norm + v.norm := by
    have := FreeGroup.norm_mul_le u⁻¹ v; rwa [FreeGroup.norm_inv_eq] at this
  have hn' : 3 ^ (u⁻¹ * v).norm + 1 < (n : ℤ) := by
    have : (3:ℤ) ^ (u⁻¹ * v).norm ≤ 3 ^ (u.norm + v.norm) := pow_le_pow_right₀ (by norm_num) hle
    linarith
  apply sanov n _ h1 hn'
  have : phi n (u⁻¹ * v) = 1 := by
    have h2 : (phi n).rangeRestrict u = (phi n).rangeRestrict v := h
    have h3 := congrArg Subtype.val h2
    simp only [MonoidHom.coe_rangeRestrict] at h3
    rw [map_mul, map_inv, h3, inv_mul_cancel]
  rw [this]; rfl

section cut
variable (n r : ℕ) (hn : 3 ^ (2 * r + 1) + 1 < (n : ℤ)) (i : Fin 2)

noncomputable def wd (x : GG n) : FreeGroup (Fin 2) :=
  if h : ∃ w : FreeGroup (Fin 2), w.norm ≤ r ∧ psi n w = x then Classical.choose h else 1

lemma wd_spec (x : GG n) (hx : x ∈ ball (SS n) r) : (wd n r x).norm ≤ r ∧ psi n (wd n r x) = x := by
  have h := ball_to_word n r x hx
  unfold wd
  rw [dif_pos h]
  exact Classical.choose_spec h

def side (x : GG n) : Prop := (wd n r x).toWord.head? = some (i, true)

include hn in
lemma inj_r (u v : FreeGroup (Fin 2)) (hu : u.norm ≤ r) (hv : v.norm ≤ r + 1)
    (h : psi n u = psi n v) : u = v := by
  apply psi_inj n u v h
  have : (3:ℤ) ^ (u.norm + v.norm) ≤ 3 ^ (2 * r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

include hn in
lemma wd_one (hr : 0 < r) : wd n r 1 = 1 := by
  have h1 : (1 : GG n) ∈ ball (SS n) r := ball_mono _ (Nat.zero_le r) (by
    have h0 : ball (SS n) 0 = {1} := rfl
    rw [h0]; exact Finset.mem_singleton_self _)
  obtain ⟨hnorm, hpsi⟩ := wd_spec n r 1 h1
  exact inj_r n r hn _ 1 hnorm (by simp [FreeGroup.norm_one]) (by rw [hpsi, map_one])

lemma ga_mem (hr : 0 < r) : ga n i ∈ ball (SS n) r := by
  have := word_in_ball n [(i, true)]
  exact ball_mono _ (by simp; omega) this

include hn in
lemma wd_ga (hr : 0 < r) : wd n r (ga n i) = FreeGroup.of i := by
  obtain ⟨hnorm, hpsi⟩ := wd_spec n r _ (ga_mem n r i hr)
  exact inj_r n r hn _ _ hnorm (by rw [FreeGroup.norm_of]; omega) hpsi

include hn in
lemma tree (hr : 0 < r) (x y : GG n) (hx : x ∈ ball (SS n) r) (hy : y ∈ ball (SS n) r)
    (hxy : x⁻¹ * y ∈ SS n) (hside : side n r i x ≠ side n r i y) :
    (x = 1 ∧ y = ga n i) ∨ (x = ga n i ∧ y = 1) := by
  obtain ⟨hwx, hpx⟩ := wd_spec n r x hx
  obtain ⟨hwy, hpy⟩ := wd_spec n r y hy
  obtain ⟨l, hl⟩ := SS_letter n _ hxy
  have hy' : psi n (wd n r y) = psi n (wd n r x * FreeGroup.mk [l]) := by
    rw [map_mul, hl, hpx, hpy, mul_inv_cancel_left]
  have hwyeq : wd n r y = wd n r x * FreeGroup.mk [l] := by
    apply inj_r n r hn _ _ hwy _ hy'
    have := FreeGroup.norm_mul_le (wd n r x) (FreeGroup.mk [l])
    rw [norm_letter] at this; omega
  unfold side at hside
  by_cases h0 : (wd n r x).toWord = []
  · rw [FreeGroup.toWord_eq_nil_iff] at h0
    rw [h0, one_mul] at hwyeq
    left
    refine ⟨by rw [← hpx, h0, map_one], ?_⟩
    rw [h0, FreeGroup.toWord_one, hwyeq, FreeGroup.toWord_mk,
      FreeGroup.IsReduced.singleton.reduce_eq] at hside
    simp only [List.head?_nil, List.head?_cons] at hside
    have hl' : l = (i, true) := by
      by_contra hc; apply hside; simp [hc]
    rw [← hpy, hwyeq, hl']; rfl
  by_cases h1 : (wd n r x).toWord = [(l.1, !l.2)]
  · have hwx1 : wd n r x = FreeGroup.mk [(l.1, !l.2)] := by
      rw [← h1, FreeGroup.mk_toWord]
    have hwy1 : wd n r y = 1 := by
      rw [hwyeq, hwx1, FreeGroup.mul_mk]
      have : [(l.1, !l.2)] ++ [l] = (l.1, !l.2) :: (l.1, !(!l.2)) :: [] := by simp
      rw [this]
      show FreeGroup.mk _ = FreeGroup.mk []
      exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))
    right
    rw [hwy1, FreeGroup.toWord_one, h1] at hside
    simp only [List.head?_nil, List.head?_cons] at hside
    have hl' : (l.1, !l.2) = (i, true) := by
      by_contra hc; apply hside; simp [hc]
    refine ⟨?_, by rw [← hpy, hwy1, map_one]⟩
    rw [← hpx, hwx1, hl']; rfl
  · exfalso
    apply hside
    rw [hwyeq, head_mul_letter _ l h0 h1]

include hn in
lemma energy_ge_one (hr : 0 < r) (f : Current (GG n)) (hf : unitFlow (SS n) 1 (ga n i) f)
    (hfit : fits f (ball (SS n) r)) : 1 ≤ energy f := by
  obtain ⟨hanti, hS, hnet⟩ := hf
  set s := ga n i
  have hs1 : s ≠ 1 := by
    intro h; have := zc_ga n i; rw [show ga n i = s from rfl, h, zc_one] at this; simp at this
  let A : Finset (GG n) := (ball (SS n) r).filter (fun x => ¬ side n r i x)
  have h1A : (1 : GG n) ∈ A := by
    refine Finset.mem_filter.mpr ⟨ball_mono _ (Nat.zero_le r) (by
      have h0 : ball (SS n) 0 = {1} := rfl
      rw [h0]; exact Finset.mem_singleton_self _), ?_⟩
    unfold side; rw [wd_one n r hn hr]; simp
  have hsA : s ∉ A := by
    intro h
    have := (Finset.mem_filter.mp h).2
    apply this; unfold side; rw [wd_ga n r hn i hr]; simp [FreeGroup.toWord_of]
  set T := f.support
  -- sum of net over A
  have hsum1 : ∑ e ∈ T, (if e.1 ∈ A then f e else 0) = 1 := by
    have : ∑ v ∈ A, net f v = 1 := by
      simp_rw [hnet]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' A 1, Finset.sum_ite_eq' A s]
      simp [h1A, hsA]
    rw [← this]
    unfold net
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_ite_eq]
  have hT : ∀ e, e ∈ T ↔ e.swap ∈ T := by
    intro e
    simp only [T, Finsupp.mem_support_iff]
    have := hanti e.1 e.2
    constructor
    · intro h h'; apply h; rw [this]; simp [Prod.swap] at h'; rw [h']; simp
    · intro h h'; apply h; simp only [Prod.swap]; rw [hanti e.2 e.1]; rw [h']; simp
  have hsum2 : ∑ e ∈ T, (if e.2 ∈ A then f e else 0) = -1 := by
    rw [← hsum1, ← Finset.sum_neg_distrib]
    apply Finset.sum_nbij' Prod.swap Prod.swap
    · intro e he; exact (hT e).mp he
    · intro e he; exact (hT e).mp he
    · intro e _; rfl
    · intro e _; rfl
    · intro e _
      simp only [Prod.fst_swap]
      have : f e = - f e.swap := hanti e.1 e.2
      split_ifs <;> simp [this]
  have hsum3 : ∑ e ∈ T, ((if e.1 ∈ A then f e else 0) - (if e.2 ∈ A then f e else 0)) = 2 := by
    rw [Finset.sum_sub_distrib, hsum1, hsum2]; norm_num
  set p : GG n × GG n := (1, s)
  set p' : GG n × GG n := (s, 1)
  have hpp : p ≠ p' := by
    intro h; simp only [p, p', Prod.mk.injEq] at h; exact hs1 h.2
  have hzero : ∀ e ∈ T, e ≠ p → e ≠ p' →
      ((if e.1 ∈ A then f e else 0) - (if e.2 ∈ A then f e else 0)) = 0 := by
    intro e he hp hp'
    obtain ⟨hb1, hb2⟩ := hfit e he
    by_contra hne
    have hsd : side n r i e.1 ≠ side n r i e.2 := by
      intro hsd
      apply hne
      have : (e.1 ∈ A ↔ e.2 ∈ A) := by
        simp only [A, Finset.mem_filter, hb1, hb2, true_and, hsd]
      by_cases h : e.1 ∈ A
      · rw [if_pos h, if_pos (this.mp h)]; ring
      · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]; ring
    rcases tree n r hn i hr e.1 e.2 hb1 hb2 (hS e he) hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hp (Prod.ext h1 h2)
    · exact hp' (Prod.ext h1 h2)
  have hfp : f p = 1 := by
    have hext : ∑ e ∈ T, ((if e.1 ∈ A then f e else 0) - (if e.2 ∈ A then f e else 0)) =
        ∑ e ∈ T ∪ {p, p'}, ((if e.1 ∈ A then f e else 0) - (if e.2 ∈ A then f e else 0)) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro e _ he
      have : f e = 0 := Finsupp.notMem_support_iff.mp he
      simp [this]
    have hres : ∑ e ∈ T ∪ {p, p'}, ((if e.1 ∈ A then f e else 0) - (if e.2 ∈ A then f e else 0)) =
        ∑ e ∈ ({p, p'} : Finset _), ((if e.1 ∈ A then f e else 0) - (if e.2 ∈ A then f e else 0)) := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro e he he2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he2
      rcases Finset.mem_union.mp he with he | he
      · exact hzero e he he2.1 he2.2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he | he
        · exact absurd he he2.1
        · exact absurd he he2.2
    rw [hext, hres, Finset.sum_pair hpp] at hsum3
    have hfp' : f p' = - f p := hanti s 1
    simp only [p, p', h1A, hsA, if_true, if_false] at hsum3 hfp'
    simp only [p]
    linarith
  have hfp' : f p' = -1 := by
    have : f p' = - f p := hanti s 1
    rw [this, hfp]
  unfold energy
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have hpT : p ∈ T := by simp [T, hfp]
  have hp'T : p' ∈ T := by simp [T, hfp']
  have hsub : ({p, p'} : Finset _) ⊆ T := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  calc 1 * 2 = ∑ e ∈ ({p, p'} : Finset _), (f e) ^ 2 := by
        rw [Finset.sum_pair hpp, hfp, hfp']; norm_num
    _ ≤ ∑ e ∈ T, (f e) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = f.sum (fun _ c => c ^ 2) := rfl

include hn in
theorem finiteR_eq_one (hr : 0 < r) : finiteR (SS n) 1 (ga n i) r = 1 := by
  set s := ga n i
  have hs1 : s ≠ 1 := by
    intro h; have := zc_ga n i; rw [show ga n i = s from rfl, h, zc_one] at this; simp at this
  let pp : Unit → GG n × GG n := fun _ => (1, s)
  have hflow : unitFlow (SS n) 1 s (cur pp (fun _ => 1)) := by
    apply unitFlow_cur (SS n) (SS_inv n) pp _
    · intro _; simp only [pp, inv_one, one_mul]; simp only [SS, s, Finset.mem_insert, Finset.mem_singleton]
      rcases fin2_cases i with rfl | rfl <;> simp
    · intro v
      simp only [pp, Finset.univ_unique, Finset.sum_singleton, one_mul]
      by_cases h1 : v = 1 <;> by_cases h2 : v = s <;> simp_all [eq_comm]
  have hfit : fits (cur pp (fun _ => 1)) (ball (SS n) r) := by
    intro e he
    obtain ⟨_, he⟩ := cur_support pp _ e he
    have h1 : (1 : GG n) ∈ ball (SS n) r := ball_mono _ (Nat.zero_le r) (by
      have h0 : ball (SS n) 0 = {1} := rfl
      rw [h0]; exact Finset.mem_singleton_self _)
    have h2 := ga_mem n r i hr
    rcases he with he | he <;> rw [← he] <;> exact ⟨by simpa [pp] using by first | exact h1 | exact h2,
      by simpa [pp] using by first | exact h2 | exact h1⟩
  have hen : energy (cur pp (fun _ => 1)) = 1 := by
    rw [energy_cur pp _ (fun _ _ _ => rfl)]
    · simp
    · intro _ _ h; simp only [pp, Prod.swap_prod_mk, Prod.mk.injEq] at h; exact hs1 h.2
  apply le_antisymm
  · rw [← hen]
    unfold finiteR
    exact csInf_le (energies_bdd _ _ _ _) ⟨_, hflow, hfit, rfl⟩
  · unfold finiteR
    apply le_csInf (⟨energy (cur pp (fun _ => 1)), cur pp (fun _ => 1), hflow, hfit, rfl⟩ :
      (energies (SS n) 1 s (fun f => fits f (ball (SS n) r))).Nonempty)
    rintro t ⟨f, hf, hfit', rfl⟩
    exact energy_ge_one n r hn i hr f hf hfit'
end cut

section strip
variable (n : ℕ) (hn2 : 9 + 1 < (n : ℤ))

def K0 := {g : GG n // zc g = 0}

lemma K0_finite (hn : 0 < n) : Finite (K0 n) := by
  haveI : NeZero n := ⟨by omega⟩
  apply Finite.of_injective (fun g : K0 n => g.1.1.1)
  intro g h e
  apply Subtype.ext; apply Subtype.ext
  apply Prod.ext e
  have h1 := g.2; have h2 := h.2
  simp only [zc] at h1 h2
  rw [toAdd_eq_zero] at h1 h2
  rw [h1, h2]

include hn2 in
lemma ga_ne : ga n 0 ≠ ga n 1 := by
  intro h
  have := psi_inj n _ _ h (by simp [FreeGroup.norm_of]; linarith)
  exact absurd (FreeGroup.of_injective this) (by decide)

lemma zc_K0 (x : K0 n) : zc x.1 = 0 := x.2

noncomputable def iota (N : ℕ) : Fin (N + 1) × K0 n → GG n := fun v => (ga n 0) ^ (v.1 : ℕ) * v.2.1

lemma zc_iota (N : ℕ) (v : Fin (N + 1) × K0 n) : zc (iota n N v) = v.1 := by
  simp [iota, zc_mul, zc_pow, zc_ga, zc_K0]

lemma iota_inj (N : ℕ) : Function.Injective (iota n N) := by
  intro v w h
  have hz := congrArg zc h
  rw [zc_iota, zc_iota] at hz
  have h1 : v.1 = w.1 := Fin.ext (by exact_mod_cast hz)
  have h2 : v.2.1 = w.2.1 := by
    simp only [iota] at h; rw [h1] at h; exact mul_left_cancel h
  exact Prod.ext h1 (Subtype.ext h2)

def hdK (x : K0 n) (j : Fin 2) : K0 n :=
  ⟨(ga n 0)⁻¹ * x.1 * ga n j, by simp [zc_mul, zc_inv, zc_ga, zc_K0]⟩

def tlE (N : ℕ) : Fin N × K0 n × Fin 2 → Fin (N + 1) × K0 n := fun e => (e.1.castSucc, e.2.1)
def hdE (N : ℕ) : Fin N × K0 n × Fin 2 → Fin (N + 1) × K0 n := fun e => (e.1.succ, hdK n e.2.1 e.2.2)

lemma iota_hd (N : ℕ) (e : Fin N × K0 n × Fin 2) :
    iota n N (hdE n N e) = iota n N (tlE n N e) * ga n e.2.2 := by
  simp only [iota, hdE, tlE, hdK, Fin.val_succ, Fin.val_castSucc, pow_succ]
  group

include hn2 in
theorem strip_bound (hn : 0 < n) (N : ℕ) [Fintype (K0 n)] :
    (N : ℝ) * Fintype.card (K0 n) * (freeR (SS n) 1 (ga n 0) + freeR (SS n) 1 (ga n 1)) ≤
      (N + 1 : ℝ) * Fintype.card (K0 n) := by
  classical
  obtain ⟨θ, hθ, hsum⟩ := @FosterAux.foster _ _ _ _ (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (tlE n N) (hdE n N)
  have hedge : ∀ e : Fin N × K0 n × Fin 2,
      freeR (SS n) 1 (ga n e.2.2) ≤ ∑ e', (θ e e') ^ 2 := by
    intro e
    let j : Fin (N + 1) × K0 n → GG n := fun v => (iota n N (tlE n N e))⁻¹ * iota n N v
    have hj : Function.Injective j := fun v w h => iota_inj n N (mul_left_cancel h)
    have key := freeR_le_of_abstract (SS n) (SS_inv n) (tlE n N) (hdE n N) j hj ?_ ?_ ?_ (θ e)
      (tlE n N e) (hdE n N e) (hθ e)
    · have h1 : j (tlE n N e) = 1 := by simp [j]
      have h2 : j (hdE n N e) = ga n e.2.2 := by simp [j, iota_hd]
      rwa [h1, h2] at key
    · intro e'
      simp only [j, iota_hd]
      rw [show ∀ x y t : GG n, (x⁻¹ * y)⁻¹ * (x⁻¹ * (y * t)) = t from fun x y t => by group]
      rcases fin2_cases e'.2.2 with h | h <;> rw [h] <;> simp [SS]
    · intro e1 e2 h1 h2
      simp only [tlE, hdE, Prod.mk.injEq] at h1 h2
      obtain ⟨k1, x1, j1⟩ := e1
      obtain ⟨k2, x2, j2⟩ := e2
      simp only at h1 h2
      have hk : k1 = k2 := Fin.castSucc_injective _ h1.1
      subst hk; obtain ⟨-, h1⟩ := h1; subst h1
      have h3 := congrArg Subtype.val h2.2
      simp only [hdK] at h3
      have h4 : ga n j1 = ga n j2 := mul_left_cancel h3
      have hj12 : j1 = j2 := by
        rcases fin2_cases j1 with rfl | rfl <;> rcases fin2_cases j2 with rfl | rfl
        · rfl
        · exact absurd h4 (ga_ne n hn2)
        · exact absurd h4.symm (ga_ne n hn2)
        · rfl
      rw [hj12]
    · intro e1 e2 ⟨h1, h2⟩
      have a1 := congrArg (fun v => (v.1 : ℕ)) h1
      have a2 := congrArg (fun v => (v.1 : ℕ)) h2
      simp [tlE, hdE] at a1 a2
      omega
  have htot : ∑ e : Fin N × K0 n × Fin 2, freeR (SS n) 1 (ga n e.2.2) ≤ Fintype.card (Fin (N + 1) × K0 n) :=
    (Finset.sum_le_sum (fun e _ => hedge e)).trans hsum
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at htot
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htot
  push_cast at htot
  linarith

include hn2 in
theorem sum_le_one (hn : 0 < n) : freeR (SS n) 1 (ga n 0) + freeR (SS n) 1 (ga n 1) ≤ 1 := by
  haveI := K0_finite n hn
  haveI : Fintype (K0 n) := Fintype.ofFinite _
  have hc : (0 : ℝ) < Fintype.card (K0 n) := by
    have : 0 < Fintype.card (K0 n) := Fintype.card_pos_iff.mpr ⟨⟨1, zc_one⟩⟩
    exact_mod_cast this
  by_contra hcon
  push Not at hcon
  set R := freeR (SS n) 1 (ga n 0) + freeR (SS n) 1 (ga n 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (R - 1))
  have hb := strip_bound n hn2 hn N
  have hR : 0 < R - 1 := by linarith
  have : (N : ℝ) * (R - 1) > 1 := by
    rw [div_lt_iff₀ hR] at hN; linarith
  have h2 : (N : ℝ) * R ≤ N + 1 := by
    have := hb
    rw [mul_comm (N : ℝ), mul_assoc, mul_comm ((N:ℝ) + 1)] at this
    exact le_of_mul_le_mul_left this hc
  nlinarith


lemma ne_of_zc {n : ℕ} {x y : GG n} (h : zc x ≠ zc y) : x ≠ y := fun h' => h (by rw [h'])

include hn2 in
lemma card_SS : (SS n).card = 4 := by
  have z0 := zc_ga n 0
  have z1 := zc_ga n 1
  have hne := ga_ne n hn2
  unfold SS
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact ne_of_zc (by rw [zc_inv, z1]; norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨ne_of_zc (by rw [zc_inv, z0, z1]; norm_num), fun h => hne (inv_inj.mp h)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨ne_of_zc (by rw [zc_inv, z0]; norm_num), hne, ne_of_zc (by rw [zc_inv, z0, z1]; norm_num)⟩

lemma finiteByZ_GG (hn : 0 < n) : finiteByZ (GG n) := by
  let f : GG n →* Multiplicative ℤ := (MonoidHom.snd (SL n) (Multiplicative ℤ)).comp (phi n).range.subtype
  have hf : ∀ g, f g = Multiplicative.ofAdd (zc g) := fun g => rfl
  refine ⟨f, ?_, ?_⟩
  · intro y
    refine ⟨(ga n 0) ^ (Multiplicative.toAdd y), ?_⟩
    rw [hf]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    have : ∀ k : ℤ, zc ((ga n 0) ^ k) = k := by
      intro k
      have h := map_zpow f (ga n 0) k
      rw [hf, hf, zc_ga] at h
      have := congrArg Multiplicative.toAdd h
      simpa using this
    exact this _
  · haveI := K0_finite n hn
    apply (Set.finite_range (fun x : K0 n => x.1)).subset
    intro g hg
    refine ⟨⟨g, ?_⟩, rfl⟩
    have : f g = 1 := hg
    rw [hf] at this
    simpa using this
end strip
end MO195557S

open OMA.S_mo_195557 in
theorem final_main :
    (∀ (G : Type) [Group G] (S : Finset G) (x y : G),
      marking S → (∃ f, unitFlow S x y f) →
      Filter.Tendsto (finiteR S x y) Filter.atTop (nhds (freeR S x y))) ∧
    (∀ r : ℕ, 0 < r → ∃ (G : Type) (_ : Group G) (S : Finset G),
      marking S ∧ S.card = 4 ∧ finiteByZ G ∧
      ∃ s ∈ S, finiteR S 1 s r = 1 ∧ freeR S 1 s ≤ 1/2) := by
  refine ⟨MO195557.part1, ?_⟩
  intro r hr
  set n := 3 ^ (2 * r + 1) + 2 with hndef
  have hn : 3 ^ (2 * r + 1) + 1 < (n : ℤ) := by rw [hndef]; push_cast; linarith
  have h27 : (27 : ℤ) ≤ 3 ^ (2 * r + 1) := by
    have : (3:ℤ) ^ 3 ≤ 3 ^ (2 * r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have hn2 : 9 + 1 < (n : ℤ) := by linarith
  have hn0 : 0 < n := by rw [hndef]; positivity
  refine ⟨MO195557S.GG n, inferInstance, MO195557S.SS n, MO195557S.marking_SS n,
    MO195557S.card_SS n hn2, MO195557S.finiteByZ_GG n hn0, ?_⟩
  have hsum := MO195557S.sum_le_one n hn2 hn0
  by_cases h0 : freeR (MO195557S.SS n) 1 (MO195557S.ga n 0) ≤ 1 / 2
  · refine ⟨MO195557S.ga n 0, by simp [MO195557S.SS], MO195557S.finiteR_eq_one n r hn 0 hr, h0⟩
  · refine ⟨MO195557S.ga n 1, by simp [MO195557S.SS], MO195557S.finiteR_eq_one n r hn 1 hr, ?_⟩
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_195557.main := final_main
