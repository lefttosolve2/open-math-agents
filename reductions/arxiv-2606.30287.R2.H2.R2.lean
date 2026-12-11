import OMAReductions.R_arxiv_2606_30287_R2

/-!
# Exterior weights distinguished by threshold ties

Fix the critical set, its individual weights, the total weight, and the bias.
Constrain each losing subset of the initial profile to remain at or below the
threshold. These linear inequalities define a closed chamber. On the compact
part between the initial minimum and maximum coordinate weights, minimize
the sum of the squared weights.

Equalizing unequal exterior weights strictly decreases this objective. If no
threshold subset contains the lighter coordinate and omits the heavier one,
a positive transfer toward equality keeps every losing subset losing. Thus a
minimizer has an oriented exactly-threshold witness for every unequal exterior
pair. The two remaining steps treat uniform and nonuniform exterior weights.
The original packing stays feasible because every original packing bin was a
losing subset. Strict winners and ties are treated separately throughout.

The parent reduction and its strict critical-subset form are from @Ico-NLE,
#42953. This reduction imports only that merged parent.
-/

noncomputable section

open Finset

namespace BernoulliTransfer

/-- Along a transfer with upward slopes one and all other slopes nonpositive,
stop at the first losing atom to reach the strict threshold, or at the cap.
At every intermediate point, no initially losing atom has become a winner. -/
theorem first_contact {Ω : Type*} [Fintype Ω] (v d : Ω → ℝ) (p D : ℝ)
    (hD : 0 ≤ D) (slope : ∀ x, d x ≤ 0 ∨ d x = 1) :
    ∃ t, 0 ≤ t ∧ t ≤ D ∧
      (∀ u, 0 ≤ u → u ≤ t → ∀ x, v x ≤ p → v x + u*d x ≤ p) ∧
      (t = D ∨ ∃ x, d x = 1 ∧ v x ≤ p ∧ v x + t = p) := by
  classical
  let up := univ.filter (fun x : Ω => d x = 1 ∧ v x ≤ p)
  let walls := insert D (up.image (fun x => p-v x))
  have cap : D ∈ walls := mem_insert_self _ _
  let t := walls.min' ⟨D,cap⟩
  have before (x : Ω) (hx : d x = 1) (hxp : v x ≤ p) : t ≤ p-v x :=
    min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨x, mem_filter.mpr
      ⟨mem_univ _, hx, hxp⟩, rfl⟩))
  refine ⟨t, le_min' _ _ _ ?_, min'_le _ _ cap, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hD
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact sub_nonneg.mpr (mem_filter.mp hx).2.2
  · intro u hu hut x hx
    rcases slope x with hd | hd
    · linarith [mul_nonpos_of_nonneg_of_nonpos hu hd]
    · rw [hd,mul_one]
      linarith [before x hd hx]
  · have hmem : t ∈ walls := min'_mem _ _
    rcases mem_insert.mp hmem with h | h
    · exact Or.inl h
    · obtain ⟨x,hx,ht⟩ := mem_image.mp h
      obtain ⟨hd,hp⟩ := (mem_filter.mp hx).2
      exact Or.inr ⟨x,hd,hp,by linarith⟩

/-- At a point with no oriented threshold tie, the first-contact segment is
nontrivial. This includes cases with other (static or downward) ties. -/
theorem positive_safe_step {Ω : Type*} [Fintype Ω] (v d : Ω → ℝ) (p D : ℝ)
    (hD : 0 < D) (slope : ∀ x, d x ≤ 0 ∨ d x = 1)
    (h : ¬ ∃ x, d x = 1 ∧ v x = p) :
    ∃ t, 0 < t ∧ t ≤ D ∧ ∀ x, v x ≤ p → v x + t*d x ≤ p := by
  obtain ⟨t,ht,htD,safe,stop⟩ := first_contact v d p D hD.le slope
  refine ⟨t, lt_of_le_of_ne ht ?_, htD, safe t ht le_rfl⟩
  rintro rfl
  rcases stop with h' | ⟨x,hd,_,hv⟩
  · linarith
  · exact h ⟨x,hd,by linarith⟩

/-- The objective can use arbitrary nonnegative atom weights, in particular
the exact Bernoulli product masses at the unchanged critical bias. -/
theorem score_mono {Ω : Type*} [Fintype Ω] (m v w : Ω → ℝ) (p : ℝ)
    (hm : ∀ x, 0 ≤ m x) (h : ∀ x, v x ≤ p → w x ≤ p) :
    (∑ x, m x * (if p < w x then 1 else 0)) ≤
      ∑ x, m x * (if p < v x then 1 else 0) := by
  classical
  apply sum_le_sum
  intro x _
  by_cases hv : p < v x
  · simp only [if_pos hv, mul_one]
    split <;> simp [hm]
  · simp [hv, not_lt.mpr (h x (le_of_not_gt hv))]

end BernoulliTransfer

end

noncomputable section

open Finset
namespace BernoulliTransfer
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem shifted_sum (w : ι → ℝ) (i j : ι) (t : ℝ) (A : Finset ι) :
    ∑ k ∈ A, (w k + (if k = i then t else 0) - (if k = j then t else 0)) =
      (∑ k ∈ A, w k) + (if i∈A then t else 0) - (if j∈A then t else 0) := by
  classical
  simp [sum_sub_distrib,sum_add_distrib]

theorem shifted_squares (w : ι → ℝ) (i j : ι) (hij : i≠j) (t : ℝ) :
    ∑ k, ((w k + (if k = i then t else 0) - (if k = j then t else 0)))^2 =
      (∑ k, (w k)^2) + (2*t*(w i-w j+t)) := by
  classical
  have h k : ((w k + (if k = i then t else 0) - (if k = j then t else 0)))^2 = (w k)^2 +
      (if k=i then 2*t*(w i)+t^2 else 0) + (if k=j then -2*t*(w j)+t^2 else 0) := by
    by_cases hi : k=i
    · subst k; simp [hij]; ring
    by_cases hj : k=j
    · subst k; simp [hi]; ring
    · simp [hi,hj]
  simp only [h,sum_add_distrib]
  simp
  ring

/-- Every unequal exterior pair in one packing bin of a least-energy
representative is distinguished by an oriented exactly-threshold subset. -/
theorem rigid_of_minimal (w0 w : ι → ℝ) (S : Finset ι) (y : ι → Fin 4)
    (p lo hi : ℝ) (hw : ((∀ k, lo ≤ w k ∧ w k ≤ hi) ∧ (∀ k ∈ S, w k = w0 k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), w k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w0 k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w0 k) ≤ p → (∑ k ∈ A, w k) ≤ p)))
    (hmin : ∀ (v : ι → ℝ), ((∀ k, lo ≤ v k ∧ v k ≤ hi) ∧ (∀ k ∈ S, v k = w0 k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), v k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w0 k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w0 k) ≤ p → (∑ k ∈ A, v k) ≤ p)) → (∑ k, (w k)^2) ≤ ∑ k, (v k)^2)
    {i j : ι} (hiS : i∉S) (hjS : j∉S) (hy : y i = y j) (hl : w i < w j) :
    ∃ A : Finset ι, i ∈ A ∧ j ∉ A ∧ (∑ k ∈ A, w k) = p := by
  classical
  by_contra none
  have hij : i ≠ j := by rintro rfl; exact (lt_irrefl _ hl)
  let σ (A : Finset ι) : ℝ := (if i∈A then 1 else 0) - (if j∈A then 1 else 0)
  let v (A : Finset ι) := ∑ k ∈ A, w k
  have slope (A : Finset ι) : σ A ≤ 0 ∨ σ A = 1 := by
    by_cases h : i∈A <;> by_cases h' : j∈A <;> norm_num [σ,h,h']
  have untied : ¬∃ A, σ A=1 ∧ v A=p := by
    rintro ⟨A,hd,hv⟩
    by_cases h : i∈A <;> by_cases h' : j∈A <;> norm_num [σ,h,h'] at hd
    exact none ⟨A,h,h',hv⟩
  obtain ⟨t,ht,hcap,safe⟩ := positive_safe_step v σ p ((w j-w i)/2)
    (by linarith) slope untied
  have step (A : Finset ι) : (∑ k ∈ A, (w k + (if k = i then t else 0) - (if k = j then t else 0))) = v A + t*σ A := by
    rw [shifted_sum]
    by_cases h : i∈A <;> by_cases h' : j∈A <;> simp [σ,v,h,h',sub_eq_add_neg]
  have adm : ((∀ k, lo ≤ (w k + (if k = i then t else 0) - (if k = j then t else 0)) ∧ (w k + (if k = i then t else 0) - (if k = j then t else 0)) ≤ hi) ∧
      (∀ k ∈ S, (w k + (if k = i then t else 0) - (if k = j then t else 0)) = w0 k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), (w k + (if k = i then t else 0) - (if k = j then t else 0))) =
        ∑ k ∈ univ.filter (fun k => y k = c), w0 k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w0 k) ≤ p → (∑ k ∈ A, (w k + (if k = i then t else 0) - (if k = j then t else 0))) ≤ p)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases ki : k=i
      · subst k; have a:=hw.1 i; have b:=hw.1 j
        simp [hij]; constructor <;> linarith
      by_cases kj : k=j
      · subst k; have a:=hw.1 i; have b:=hw.1 j
        simp [ki]; constructor <;> linarith
      · simpa [ki,kj] using hw.1 k
    · intro k hk
      have ki : k≠i := fun h => hiS (h ▸ hk)
      have kj : k≠j := fun h => hjS (h ▸ hk)
      simpa [ki,kj] using hw.2.1 k hk
    · intro c
      rw [shifted_sum,←hw.2.2.1 c]
      simp [hy]
    · intro A hA
      rw [step]
      exact safe A (hw.2.2.2 A hA)
  have minimum:=hmin _ adm
  rw [shifted_squares _ _ _ hij] at minimum
  have negative : 2*t*(w i-w j+t)<0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

end BernoulliTransfer

end

noncomputable section

open Finset Set
namespace BernoulliTransfer
variable {ι : Type*} [Fintype ι]

private theorem closed_forall {X I : Type*} [TopologicalSpace X] {P : I → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  simpa only [← ofPred_forall] using isClosed_iInter h

theorem compact_chamber (w₀ : ι → ℝ) (S : Finset ι) (y : ι → Fin 4) (p lo hi : ℝ) :
    IsCompact {w : ι → ℝ | ((∀ k, lo ≤ w k ∧ w k ≤ hi) ∧ (∀ k ∈ S, w k = w₀ k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), w k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w₀ k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w₀ k) ≤ p → (∑ k ∈ A, w k) ≤ p))} := by
  let C : Set (ι → ℝ) := {w | (∀ i, lo ≤ w i ∧ w i ≤ hi) ∧
    (∀ i : S, w i = w₀ i) ∧
    (∀ c : Fin 4, ∑ k ∈ univ.filter (fun k => y k=c), w k =
      ∑ k ∈ univ.filter (fun k => y k=c), w₀ k) ∧
    ∀ A : {A : Finset ι // (∑ i ∈ A, w₀ i) ≤ p}, (∑ i ∈ A.val, w i) ≤ p}
  have hEq : {w | ((∀ k, lo ≤ w k ∧ w k ≤ hi) ∧ (∀ k ∈ S, w k = w₀ k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), w k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w₀ k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w₀ k) ≤ p → (∑ k ∈ A, w k) ≤ p))} = C := by
    ext w
    constructor
    · intro h
      exact ⟨h.1, fun i => h.2.1 _ i.property,h.2.2.1, fun A => h.2.2.2 _ A.property⟩
    · rintro ⟨hb,hf,hc,hl⟩
      exact ⟨hb,fun i h => hf ⟨i,h⟩,hc, fun A h => hl ⟨A,h⟩⟩
  rw [hEq]
  have hC : IsClosed C := by
    dsimp only [C]
    refine IsClosed.inter (closed_forall fun i => ?_) (IsClosed.inter
      (closed_forall fun i => ?_) (IsClosed.inter (closed_forall fun c => ?_) (closed_forall fun A => ?_)))
    · exact (isClosed_le (f := fun _ : ι → ℝ => lo) (g := fun w => w i)
        continuous_const (continuous_apply _)).inter
        (isClosed_le (f := fun w : ι → ℝ => w i) (g := fun _ => hi) (continuous_apply _) continuous_const)
    · exact isClosed_eq (continuous_apply _) continuous_const
    · apply isClosed_eq <;> fun_prop
    · apply isClosed_le <;> fun_prop
  apply (isCompact_Icc (a := fun _ : ι => lo) (b := fun _ => hi)).of_isClosed_subset hC
  intro w hw
  exact ⟨fun i => (hw.1 i).1,fun i => (hw.1 i).2⟩

theorem chamber_minimizer (w₀ : ι → ℝ) (S : Finset ι) (y : ι → Fin 4) (p lo hi : ℝ)
    (hb : ∀ i, lo ≤ w₀ i ∧ w₀ i ≤ hi) :
    ∃ v : ι → ℝ, ((∀ k, lo ≤ v k ∧ v k ≤ hi) ∧ (∀ k ∈ S, v k = w₀ k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), v k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w₀ k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w₀ k) ≤ p → (∑ k ∈ A, v k) ≤ p)) ∧
      ∀ (u : ι → ℝ), ((∀ k, lo ≤ u k ∧ u k ≤ hi) ∧ (∀ k ∈ S, u k = w₀ k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), u k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w₀ k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w₀ k) ≤ p → (∑ k ∈ A, u k) ≤ p)) → ∑ i, (v i)^2 ≤ ∑ i, (u i)^2 := by
  have hw : ((∀ k, lo ≤ w₀ k ∧ w₀ k ≤ hi) ∧ (∀ k ∈ S, w₀ k = w₀ k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), w₀ k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w₀ k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w₀ k) ≤ p → (∑ k ∈ A, w₀ k) ≤ p)) :=
    ⟨hb, fun _ _ => rfl,fun _ => rfl, fun _ h => h⟩
  obtain ⟨v,hv,hmin⟩ := (compact_chamber w₀ S y p lo hi).exists_isMinOn ⟨w₀,hw⟩
    (f := fun u => ∑ i, (u i)^2) (by fun_prop)
  exact ⟨v,hv,fun u hu => hmin hu⟩

end BernoulliTransfer

end

noncomputable section

open Finset
namespace BernoulliTransfer

private theorem split_threshold {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m))
    (x : Fin m → Bool) :
    ((∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0) ↔
      (∑ i ∈ S, w i) < ∑ i, if x i then w i else 0 := by
  have hs := sum_add_sum_compl S (fun i => if x i then w i else 0)
  have hw : (∑ i ∈ S, if x i then 0 else w i) + (∑ i ∈ S, if x i then w i else 0) =
      ∑ i ∈ S, w i := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> simp
  constructor <;> intro h <;> linarith

theorem score_eq {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (p : ℝ)
    (hp : (∑ i ∈ S, w i)=p) :
    (∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0))
      = (∑ x : Fin _ → Bool, (∏ j, if x j then p else 1-p) *
      (if p < (∑ j, if x j then w j else 0) then (1:ℝ) else 0)) := by
  simp_rw [split_threshold, hp]

theorem chamber_score {m : ℕ} (w v : Fin m → ℝ) (S : Finset (Fin m)) (y : Fin m → Fin 4)
    (p lo hi : ℝ) (h : ((∀ k, lo ≤ v k ∧ v k ≤ hi) ∧ (∀ k ∈ S, v k = w k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), v k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w k) ≤ p → (∑ k ∈ A, v k) ≤ p))) (hp : 0≤p) (hp' : p≤1) :
    (∑ x : Fin _ → Bool, (∏ j, if x j then p else 1-p) *
      (if p < (∑ j, if x j then v j else 0) then (1:ℝ) else 0)) ≤ (∑ x : Fin _ → Bool, (∏ j, if x j then p else 1-p) *
      (if p < (∑ j, if x j then w j else 0) then (1:ℝ) else 0)) := by
  apply score_mono
  · intro x; apply prod_nonneg; intro i _; split <;> linarith
  · intro x hx
    let A := univ.filter (fun i => x i = true)
    have eq (u : Fin m → ℝ) : (∑ i ∈ A, u i) = ∑ i, if x i then u i else 0 := by
      simp [A,sum_filter]
    exact (eq v) ▸ h.2.2.2 A ((eq w).trans_le hx)

theorem chamber_sum {m : ℕ} (w v : Fin m → ℝ) (S : Finset (Fin m)) (y : Fin m → Fin 4)
    (p lo hi : ℝ) (h : ((∀ k, lo ≤ v k ∧ v k ≤ hi) ∧ (∀ k ∈ S, v k = w k) ∧
      (∀ c : Fin 4, (∑ k ∈ univ.filter (fun k => y k = c), v k) =
        ∑ k ∈ univ.filter (fun k => y k = c), w k) ∧
      (∀ A : Finset _, (∑ k ∈ A, w k) ≤ p → (∑ k ∈ A, v k) ≤ p))) : (∑ i, v i) = ∑ i, w i := by
  rw [←sum_fiberwise univ y v, ←sum_fiberwise univ y w]
  exact sum_congr rfl (fun c _ => h.2.2.1 c)

end BernoulliTransfer

end

noncomputable section

open Finset Filter Topology

namespace BernoulliTransfer

/-- At a critical threshold, the partners strictly above the pair threshold suffice
as soon as their mass strictly exceeds twice the bias. -/
theorem strict_of_large_partner {m : ℕ} (w : Fin m → ℝ) (i : Fin m) (p : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hp : (1:ℝ)/4 < p) (hthird : p < (1:ℝ)/3)
    (hmass : 2*p < ∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) :
    p ≤ ∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p) *
        (if p < (∑ j, if x j then w j else 0) then 1 else 0) := by
  classical
  let W := ∑ j, if j ≠ i ∧ p < w i+w j then w j else 0
  let T (q : ℝ) := ∑ x : Fin m → Bool, (∏ j, if x j then q else 1-q) *
      (if p < (∑ j, if x j then w j else 0) then (1:ℝ) else 0)
  have hcont : Continuous T := by
    unfold T
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro j _
    cases x j <;> simp <;> fun_prop
  have hpartners : ∀ᶠ q in 𝓝[>] p, ∀ j : Fin m, p < w i+w j → q < w i+w j := by
    rw [Filter.eventually_all]
    intro j
    by_cases h : p < w i+w j
    · exact ((gt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono (fun _ hq _ => hq)
    · exact Filter.Eventually.of_forall (fun _ hj => (h hj).elim)
  have hnear : ∀ᶠ q in 𝓝[>] p, q ≤ T q := by
    have hW : p < W/2 := by change 2*p < W at hmass; linarith
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hthird).filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds hW).filter_mono nhdsWithin_le_nhds, hpartners] with q hpq hqThird hqW hqpart
    have hpq' : p < q := hpq
    have hq0 : (0:ℝ) ≤ q := by linarith
    have hq1 : q ≤ 1 := by linarith
    have hweight : W ≤ ∑ j, if j ≠ i ∧ q ≤ w i+w j then w j else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ≠ i ∧ p < w i+w j
      · rw [if_pos hj, if_pos ⟨hj.1,(hqpart j hj.2).le⟩]
      · rw [if_neg hj]; split <;> simp [hw]
    apply (OMA.R_arxiv_2606_30287_R2.of_partner_weight w hw i (by linarith) hqThird.le
      (by linarith : 2*q ≤ _)).trans
    unfold OMA.S_arxiv_2606_30287.probAboveMean T
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => by split <;> linarith)
    simp only [mul_ite, mul_one, mul_zero]
    split_ifs <;> linarith
  exact le_of_tendsto_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    ((hcont.tendsto p).mono_left nhdsWithin_le_nhds) hnear

end BernoulliTransfer

end

noncomputable section

namespace OMA.R_arxiv_2606_30287_R2_H2_R2
open Finset BernoulliTransfer

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        (∀ i ∉ S, ∀ j ∉ S, w i = w j) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        ¬ (∀ i ∉ S, ∀ j ∉ S, w i = w j) →
        (∀ i ∉ S, ∀ j ∉ S, w i < w j →
          ∃ A : Finset (Fin m), i ∈ A ∧ j ∉ A ∧ (∑ k ∈ A, w k) = s) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  classical
  intro equal separated m w hm hw wt S
  dsimp only
  intro low high far light _spread _partners packed size
  obtain ⟨y,pack⟩ := packed
  let p := ∑ i ∈ S, w i
  have nonempty : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨i₀,_,hmin⟩ := exists_min_image univ w nonempty
  obtain ⟨i₁,_,hmax⟩ := exists_max_image univ w nonempty
  let tag (_ : Fin m) : Fin 4 := 0
  obtain ⟨v,hv,opt⟩ := chamber_minimizer w S tag p (w i₀) (w i₁)
    (fun i => ⟨hmin i (mem_univ _), hmax i (mem_univ _)⟩)
  have fixed : (∑ i ∈ S, v i) = p := sum_congr rfl (fun i h => hv.2.1 i h)
  have pos (i) : 0 < v i := (hw i₀).trans_le (hv.1 i).1
  have small (i) : v i < p := (hv.1 i).2.trans_lt (light i₁)
  have total : ∑ i, v i = 1 := (chamber_sum w v S tag p _ _ hv).trans wt
  have pack' (c) : (∑ i, if y i = c then v i else 0) ≤ p := by
    have cap : (∑ i ∈ univ.filter (fun i => y i=c), w i) ≤ p := by
      simpa only [sum_filter] using pack c
    simpa only [sum_filter] using hv.2.2.2 _ cap
  have p0 : 0 < p := lt_trans (by norm_num : (0:ℝ)<1/4) low
  have p1 : p ≤ 1 := high.le.trans (by norm_num)
  rw [score_eq w S p rfl]
  apply le_trans _ (chamber_score w v S tag p _ _ hv p0.le p1)
  by_cases nodom : ∀ i, (1-2*p)^3*(v i)^2 < (1-p)*(∑ j, if j=i then 0 else (v j)^2)
  · by_cases partners : ∀ i, (∑ j, if j ≠ i ∧ p < v i+v j then v j else 0) ≤ 2*p
    · have rt (i : Fin m) (hi : i∉S) (j : Fin m) (hj : j∉S)
          (hlt : v i<v j) := rigid_of_minimal w v S tag p _ _ hv opt hi hj rfl hlt
      rw [←score_eq v S p fixed]
      have a := equal m v hm pos total S
      have b := separated m v hm pos total S
      dsimp only at a b
      rw [fixed] at a b
      by_cases uniform : ∀ i ∉ S, ∀ j ∉ S, v i = v j
      · exact a low high far small nodom partners ⟨y,pack'⟩ size uniform
      · exact b low high far small nodom partners ⟨y,pack'⟩ size uniform rt
    · push Not at partners
      obtain ⟨i,h⟩ := partners
      exact strict_of_large_partner v i p (fun j => (pos j).le) low high h
  · push Not at nodom
    obtain ⟨i,h⟩ := nodom
    have bound := OMA.R_arxiv_2606_30287_R2.strict_of_coordinate v i p p0 high.le pos total h
    simpa only [mul_ite,mul_one,mul_zero] using bound

end OMA.R_arxiv_2606_30287_R2_H2_R2

end
