import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
abbrev Fs := Finset
abbrev Ms := Multiset
open Erdos114 Polynomial Complex MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Real
noncomputable section
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop :=
 ∀ n : ℕ, 28 ≤ n ->
 ∀ q : ℂ[X], q.Monic -> q.natDegree = n ->
   (∀ z, q.derivative.IsRoot z -> ‖q.eval z‖ = 1) ->
   ∃ (c : ℂ) (G : ℂ -> ℂ[X]) (F : ℝ -> ℂ[X]) (P : ℝ -> ℝ -> ℂ[X]),
     G 0 = q.comp (X + C c) /\
     (∀ β ∈ ball (0 : ℂ) 1,
       (G β).Monic /\ (G β).natDegree = n /\ (G β).coeff (n - 1) = 0) /\
     (∀ j β, β ∈ ball (0 : ℂ) 1 ->
       HasDerivAt (fun t => (G t).coeff j) (((G β)^2 % (G β).derivative).coeff j) β) /\
     (∀ t : ℝ, (∀ z, q.derivative.IsRoot z -> cexp (t * I) * q.eval z ≠ 1) ->
       (F t).Monic /\ (F t).natDegree = n /\
       (∀ z, q.derivative.IsRoot z -> ∃ y, (F t).derivative.IsRoot y /\
         (F t).eval y = q.eval z / (1 - cexp (t * I) * q.eval z)) /\
       ∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) *
         ((P r t).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
           C (r * cexp (-t * I)))).coeff k) (nhdsWithin 1 (Iio 1)) (nhds ((F t).coeff k))) /\
     (∀ r ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, (P r t).Monic /\ (P r t).natDegree = n /\
         ∀ y, (P r t).derivative.IsRoot y -> ∃ z, q.derivative.IsRoot z /\
           (P r t).eval y = (q.eval z - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval z)) /\
     (∀ r ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ,
       let β := (r : ℂ) * cexp ((t : ℂ) * I)
       (1 - r ^ 2) ^ (-(1 / (n : ℝ))) * (lemniscateLength (P r t)).toReal =
         (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal)
def H2 : Prop :=
 ∀ n : ℕ, 28 ≤ n ->
 ∀ q : ℂ[X], q.Monic -> q.natDegree = n ->
   (∀ z, q.derivative.IsRoot z -> ‖q.eval z‖ = 1) ->
 ∀ (c : ℂ) (G : ℂ -> ℂ[X]), G 0 = q.comp (X + C c) ->
     (∀ β ∈ ball (0 : ℂ) 1,
       (G β).Monic /\ (G β).natDegree = n /\ (G β).coeff (n - 1) = 0) ->
     (∀ j β, β ∈ ball (0 : ℂ) 1 ->
       HasDerivAt (fun t => (G t).coeff j) (((G β)^2 % (G β).derivative).coeff j) β) ->
   ∃ (u : ℂ -> ℂ -> ℂ) (A : ℕ -> ℂ[X]),
     (∀ β ∈ ball (0 : ℂ) 1,
       (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal =
       ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖u β z‖ ^ 2 ∂(μH[1])) /\
     ContinuousOn (Function.uncurry u) (Metric.ball (0 : ℂ) 1 ×ˢ {z : ℂ | ‖q.eval z‖ = 1}) /\
     (∀ z ∈ {z : ℂ | ‖q.eval z‖ = 1},
       DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) 1) /\
       ∀ k : ℕ, iteratedDeriv k (fun β => u β z) 0 / (k.factorial : ℂ) = (A k).eval z) /\
     A 0 = 1 /\
     A 1 = C (1 / 2 : ℂ) *
       (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative /\
     ∀ k : ℕ, (A k).natDegree = n * k /\
       (A k).leadingCoeff =
         (((∏ i ∈ Finset.range k, ((1 + 1 / (n : ℝ)) / 2 + (i : ℝ))) / (k.factorial : ℝ) : ℝ) : ℂ)
theorem main : H1 -> H2 -> OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
 intro h1 h2 n hn
 dsimp only
 intro q hq hd hc _
 obtain ⟨c,G,F,P,hG0,hG,aQ,hF,hP,hL⟩ := h1 n hn q hq hd hc
 obtain ⟨u,A,hu,hucont,hudiff,hA0,hA1,hAk⟩ := h2 n hn q hq hd hc c G hG0 hG aQ
 refine ⟨F,P,u,A,hF,fun r hr => ⟨hP r hr,fun t => ?_⟩,hucont,hudiff,hA0,hA1,hAk⟩
 rw [hL r hr t]
 apply hu
 rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_exp]
 simp [Complex.mul_re, abs_of_pos hr.1,hr.2]
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
namespace OMACombCase1
noncomputable section
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
theorem es (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
   (gf : ∀ ζ : ℂ, p.derivative.IsRoot ζ -> p.IsRoot ζ) :
   p.derivative.roots + p.roots.dedup = p.roots := by
 classical
 have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
 apply Multiset.ext.mpr
 intro ζ
 by_cases hζ : ζ ∈ p.roots
 · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
   rw [Multiset.count_add, count_roots, Multiset.count_dedup,
     if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
   have hm : 0 < p.rootMultiplicity ζ := by
     rw [← count_roots]
     exact Multiset.count_pos.mpr hζ
   omega
 · have hζ' : ζ ∉ p.derivative.roots := by
     intro h
     exact hζ ((mem_roots hp).mpr (gf ζ ((mem_roots hp').mp h)))
   simp [hζ, hζ']
theorem cQ (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree)
   (gf : ∀ ζ : ℂ, p.derivative.IsRoot ζ -> p.IsRoot ζ) :
   ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
 classical
 have lg := es p hp.ne_zero hn gf
 have lj := congrArg Multiset.card lg
 rw [Multiset.card_add,
   ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
   ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
   natDegree_derivative] at lj
 have nA : p.roots.dedup.card = 1 := by omega
 obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp nA
 have lm : p.roots = Multiset.replicate p.roots.card z₀ := by
   apply Multiset.eq_replicate_card.mpr
   intro z hz
   have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
   rw [hz₀] at hd
   exact Multiset.mem_singleton.mp hd
 refine ⟨z₀, ?_⟩
 calc
   p = (p.roots.map fun z => X - C z).prod :=
     (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
   _ = (X - C z₀) ^ p.roots.card := by rw [lm]; simp
   _ = (X - C z₀) ^ p.natDegree := by
     rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem fz (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ -> p.eval ζ = v) :
   ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
 have hq : (p - C v).Monic := by
   exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
 have hnq : 0 < (p - C v).natDegree := by simpa using hn
 have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ -> (p - C v).IsRoot ζ := by
   intro ζ hζ
   have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
   simp [IsRoot.def, hv ζ hpc]
 obtain ⟨z₀, hz₀⟩ := cQ (p - C v) hq hnq hc
 refine ⟨z₀, ?_⟩
 simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial
namespace EHP
theorem dI (p : ℂ[X]) (hp : p.Monic)
   (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
   (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ -> p.eval ζ = v) :
   p = X ^ p.natDegree + C v := by
 have lG : 0 < p.natDegree := by omega
 have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr lG.ne'
 obtain ⟨z₀, hz₀⟩ := fz p hp lG v hv
 have cK : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
 change p.coeff (p.natDegree - 1) = 0 at hc
 have lt : (p - C v).nextCoeff = 0 := by
   rw [nextCoeff_of_natDegree_pos (by simpa using lG), natDegree_sub_C,
     coeff_sub, coeff_C]
   simp [show p.natDegree - 1 ≠ 0 by omega, hc]
 have hh := congrArg Polynomial.nextCoeff cK
 rw [lt, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
   nsmul_eq_mul] at hh
 have hz : z₀ = 0 := by
   have lN : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
   exact neg_eq_zero.mp ((mul_eq_zero.mp lN).resolve_left hn₀)
 simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem cx (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hP : ∀ k, (P k).Monic)
   (eC : ∀ k, (P k).natDegree = p.natDegree)
   (dC : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   {a : ℂ} (ha : p.eval a = 0) :
   ∃ z : ℕ -> ℂ, (∀ k, (P k).eval (z k) = 0) /\ Tendsto z atTop (𝓝 a) := by
 classical
 let e : ℕ -> (Fin (p.natDegree + 1) -> ℂ) :=
   fun k j => (P k).coeff j - p.coeff j
 let δ : ℕ -> ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
 have hδpos : ∀ k, 0 < δ k := by
   intro k
   dsimp [δ]
   positivity
 have he : Tendsto e atTop (𝓝 0) := by
   apply tendsto_pi_nhds.mpr
   intro j
   simpa [e] using (dC j).sub (tendsto_const_nhds (x := p.coeff j))
 have hδ : Tendsto δ atTop (𝓝 0) := by
   simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
 have mx : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
   intro k j
   by_cases hj : j < p.natDegree + 1
   · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
       norm_le_pi_norm (e k) ⟨j, hj⟩
     exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
   · have hlt : p.natDegree < j := by omega
     rw [coeff_eq_zero_of_natDegree_lt (by rw [eC k]; exact hlt),
       coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
     exact hδpos k
 have hx : ∀ k, ∃ z ∈ (P k).roots,
     ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
   intro k
   exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
     (eC k) (mx k) (IsAlgClosed.splits _)
 choose z hz hb using hx
 refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
 have hn : p.natDegree ≠ 0 := by
   intro h
   have hp1 := (hp.natDegree_eq_zero).mp h
   simp [hp1] at ha
 have fJ : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
 have my : Tendsto
     (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
     atTop (𝓝 0) := by
   have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
     simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
   have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
     (Or.inr fJ.le)).tendsto.comp hm
   simpa [Real.zero_rpow fJ.ne'] using h.mul_const (max ‖a‖ 1)
 apply tendsto_iff_norm_sub_tendsto_zero.mpr
 exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
   my
theorem dP (P : ℕ -> ℂ[X]) (p : ℂ[X]) (n : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (z : ℕ -> ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
   Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
 have he : ∀ k, (P k).eval (z k) =
     ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
   fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
 simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
 exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def as (p : ℂ[X]) : ℂ[X] :=
 C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem be (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
   (as p).Monic := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 simp [as, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem aZ (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (as p).natDegree = p.natDegree - 1 := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 rw [as, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem bq (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
   (as p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 simp [as, IsCriticalPoint, hnz]
theorem bF (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
   (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
   ∃ z : ℕ -> ℂ, (∀ k, IsCriticalPoint (P k) (z k)) /\ Tendsto z atTop (𝓝 ζ) := by
 have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
 obtain ⟨z, hz, gP⟩ := cx
   (as p) (fun k => as (P k))
   (be p hp hn)
   (fun k => be (P k) (hP k) (hkn k))
   (fun k => by rw [aZ _ (hkn k),
     aZ _ hn, hd k])
   (fun j => by
     simp only [as, coeff_C_mul, coeff_derivative, hd]
     exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
   ((bq p hn ζ).mpr hζ)
 exact ⟨z, fun k => (bq (P k) (hkn k) (z k)).mp (hz k),
   gP⟩
theorem bG (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
   (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (M : ℕ -> ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
   (hM : ∀ k ζ, IsCriticalPoint (P k) ζ -> ‖(P k).eval ζ‖ ≤ M k)
   {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
 obtain ⟨z, hz, gP⟩ := bF
   p P hp hn hP hd hc hζ
 have he := dP P p p.natDegree
   (fun k => (hd k).le) le_rfl hc z ζ gP
 exact le_of_tendsto_of_tendsto he.norm hlimM
   (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem cZ (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 2 ≤ p.natDegree) (bA : IsCentered p)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (M : ℕ -> ℝ) (hlimM : Tendsto M atTop (𝓝 0))
   (hM : ∀ k ζ, IsCriticalPoint (P k) ζ -> ‖(P k).eval ζ‖ ≤ M k) :
   p = X ^ p.natDegree := by
 have gf : ∀ ζ, IsCriticalPoint p ζ -> p.eval ζ = 0 := by
   intro ζ hζ
   exact norm_eq_zero.mp (le_antisymm
     (bG p P hp (by omega) hP hd hc M 0
       hlimM hM hζ) (norm_nonneg _))
 simpa using dI p hp hn bA 0 gf
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def aa (n : ℕ) (a : Fin n -> ℂ) : ℂ[X] :=
 X ^ n + Polynomial.ofFn n a
theorem az (n : ℕ) (a : Fin n -> ℂ) :
   (aa n a).Monic := by
 apply (monic_X_pow n).add_of_left
 simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem af (n : ℕ) (a : Fin n -> ℂ) :
   (aa n a).natDegree = n := by
 rw [aa, natDegree_add_eq_left_of_degree_lt]
 · simp
 · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem aq (n : ℕ) (a : Fin n -> ℂ) (j : Fin n) :
   (aa n a).coeff j = a j := by
 simp [aa, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem ay (n : ℕ) (a : Fin n -> ℂ) (j : ℕ)
   (hj : n ≤ j) :
   (aa n a).coeff j = if j = n then 1 else 0 := by
 simp [aa, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
   Continuous (fun a : Fin n -> ℂ => (aa n a).coeff j) := by
 by_cases hj : j < n
 · have he : (fun a : Fin n -> ℂ => (aa n a).coeff j) =
       fun a => a ⟨j, hj⟩ := by
     funext a
     exact aq n a ⟨j, hj⟩
   rw [he]
   exact continuous_apply _
 · have he : (fun a : Fin n -> ℂ => (aa n a).coeff j) =
       fun _ => if j = n then 1 else 0 := by
     funext a
     exact ay n a j (by omega)
   rw [he]
   exact continuous_const
theorem aG (n : ℕ) (hn : 0 < n) (a : Fin n -> ℂ) :
   IsCentered (aa n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
 rw [IsCentered, af]
 exact congrArg (fun z : ℂ => z = 0)
   (aq n a ⟨n - 1, by omega⟩) |>.to_iff
theorem cX (n : ℕ) (a : Fin n -> ℂ) :
   aa n a = X ^ n ↔ a = 0 := by
 constructor
 · intro h
   funext j
   have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
   rw [aq] at hc
   simpa [coeff_X_pow, j.isLt.ne] using hc
 · rintro rfl
   simp [aa]
theorem ct (p : ℂ[X]) (hp : p.Monic) :
   aa p.natDegree (Polynomial.toFn p.natDegree p) = p := by
 ext j
 by_cases hj : j < p.natDegree
 · rw [aq _ _ ⟨j, hj⟩]
   rfl
 · rw [ay _ _ j (by omega)]
   by_cases h : j = p.natDegree
   · subst j
     simp [hp.coeff_natDegree]
   · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
     simp [h]
def em (n : ℕ) (M : ℝ) : Set (Fin n -> ℂ) :=
 {a | IsCentered (aa n a) /\
   ∀ ζ, IsCriticalPoint (aa n a) ζ ->
     ‖(aa n a).eval ζ‖ ≤ M}
theorem di (n : ℕ) (hn : 2 ≤ n) :
   ∃ ε : ℝ, 0 < ε /\ ∀ a : Fin n -> ℂ,
     IsCentered (aa n a) -> ‖a‖ = 1 ->
     ∃ ζ : ℂ, IsCriticalPoint (aa n a) ζ /\
       ε < ‖(aa n a).eval ζ‖ := by
 classical
 by_contra! h
 have hex : ∀ k : ℕ, ∃ a : Fin n -> ℂ,
     IsCentered (aa n a) /\ ‖a‖ = 1 /\
     ∀ ζ, IsCriticalPoint (aa n a) ζ ->
       ‖(aa n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
   intro k
   exact h (1 / ((k : ℝ) + 1)) (by positivity)
 choose a hac han hab using hex
 obtain ⟨v, hv, φ, hφ, gP⟩ := (isCompact_sphere (0 : Fin n -> ℂ) 1).tendsto_subseq
   (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
 have dC : ∀ j, Tendsto
     (fun k => (aa n (a (φ k))).coeff j) atTop
     (𝓝 ((aa n v).coeff j)) :=
   fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp gP
 have bA : IsCentered (aa n v) := by
   change (aa n v).coeff ((aa n v).natDegree - 1) = 0
   rw [af]
   have hz : ∀ k, (aa n (a (φ k))).coeff (n - 1) = 0 := by
     intro k
     simpa [IsCentered, af] using hac (φ k)
   exact tendsto_nhds_unique (dC (n - 1))
     (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
 have heq : aa n v = X ^ n := by
   have lT := cZ
     (aa n v) (fun k => aa n (a (φ k)))
     (az n v) (by simpa only [af])
     bA (fun k => az n (a (φ k)))
     (fun k => by simp only [af]) dC
     (fun k => 1 / ((φ k : ℝ) + 1))
     (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
     (fun k => hab (φ k))
   simpa only [af] using lT
 have mh := (cX n v).mp heq
 simp [mh] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def ao (n : ℕ) (s : ℝ) (a : Fin n -> ℂ) : Fin n -> ℂ :=
 fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n -> ℂ) :
   ao n 0 a = 0 := by
 funext j
 simp [ao, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n -> ℂ) :
   ao n 1 a = a := by
 funext j
 simp [ao]
theorem dX (n : ℕ) (a : Fin n -> ℂ) :
   Continuous (fun s : ℝ => ao n s a) := by
 apply continuous_pi
 intro j
 exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem ej (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n -> ℂ)
   (hc : IsCentered (aa n a)) :
   IsCentered (aa n (ao n s a)) := by
 rw [aG n hn] at hc ⊢
 simp [ao, hc]
theorem cb (n : ℕ) (s : ℝ) (hs : s ≠ 0)
   (a : Fin n -> ℂ) :
   aa n (ao n s a) =
     C ((s : ℂ) ^ n) * (aa n a).comp (C (s : ℂ)⁻¹ * X) := by
 have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
 ext j
 rw [coeff_C_mul, comp_C_mul_X_coeff]
 by_cases hj : j < n
 · rw [aq n (ao n s a) ⟨j, hj⟩,
     aq n a ⟨j, hj⟩]
   simp only [ao, pow_sub₀ _ hsc hj.le, inv_pow]
   ring
 · rw [ay n _ j (by omega),
     ay n _ j (by omega)]
   split_ifs with h
   · subst j
     simp [inv_pow, pow_ne_zero n hsc]
   · simp
theorem de (n : ℕ) (s : ℝ) (hs : 0 < s)
   (a : Fin n -> ℂ) (M : ℝ)
   (hM : ∀ ζ, IsCriticalPoint (aa n a) ζ ->
     ‖(aa n a).eval ζ‖ ≤ M) :
   ∀ ζ, IsCriticalPoint (aa n (ao n s a)) ζ ->
     ‖(aa n (ao n s a)).eval ζ‖ ≤ s ^ n * M := by
 intro ζ hζ
 have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
 rw [IsCriticalPoint, cb n s hs.ne',
   derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
 have gf : IsCriticalPoint (aa n a) ((s : ℂ)⁻¹ * ζ) := by
   simpa [IsCriticalPoint, hsc] using hζ
 rw [cb n s hs.ne', eval_mul, Polynomial.eval_C, eval_comp,
   eval_mul, Polynomial.eval_C, Polynomial.eval_X, norm_mul, norm_pow,
   Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
 exact mul_le_mul_of_nonneg_left (hM _ gf) (pow_nonneg hs.le n)
theorem cE (n : ℕ) (a : Fin n -> ℂ) (ha : 1 < ‖a‖) :
   ∃ s : ℝ, 0 < s /\ s ≤ 1 /\ ‖ao n s a‖ = 1 := by
 have eQ := (dX n a).norm
 have hm : (1 : ℝ) ∈ Set.Icc (‖ao n 0 a‖) (‖ao n 1 a‖) := by
   simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
   exact ⟨by norm_num, ha.le⟩
 obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
   eQ.continuousOn hm
 refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
 intro hz
 simp [← hz] at he
theorem cW (n : ℕ) (s : ℝ) (hs : 0 < s)
   (hs1 : s ≤ 1) (a : Fin n -> ℂ) (ci : ‖ao n s a‖ = 1) :
   ‖a‖ ≤ (s ^ n)⁻¹ := by
 apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
 intro j
 have hle := norm_le_pi_norm (ao n s a) j
 rw [ci] at hle
 have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
   simpa [ao, norm_mul, norm_pow, Complex.norm_real,
     Real.norm_eq_abs, abs_of_pos hs] using hle
 have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
 rw [inv_eq_one_div]
 apply (le_div_iff₀ (pow_pos hs n)).mpr
 nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]
theorem bN (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
   ∃ B : ℝ, ∀ a ∈ em n M, ‖a‖ ≤ B := by
 obtain ⟨ε, hε, hgap⟩ := di n hn
 refine ⟨max 1 (M / ε), ?_⟩
 intro a ha
 by_cases ha1 : ‖a‖ ≤ 1
 · exact ha1.trans (le_max_left _ _)
 · obtain ⟨s, hs, hs1, ci⟩ := cE n a (lt_of_not_ge ha1)
   obtain ⟨ζ, hζ, hζgap⟩ := hgap (ao n s a)
     (ej n (by omega) s a ha.1) ci
   have hb := de n s hs a M ha.2 ζ hζ
   have hεM : ε < s ^ n * M := hζgap.trans_le hb
   have lo : (s ^ n)⁻¹ ≤ M / ε := by
     apply (le_div_iff₀ hε).mpr
     apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
     simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
   exact (cW n s hs hs1 a ci).trans
     (lo.trans (le_max_right _ _))
end EHP
end
section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def ad (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem fV (p : ℂ[X]) :
   p ^ 2 = p.derivative * deformationQuotient p + ad p := by
 exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem dj (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
   (ad p).natDegree < p.natDegree - 1 := by
 have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
 simpa [ad, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def aE (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
 X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem fM (n : ℕ) : (aE n).Monic := by
 apply (monic_X_pow n).add_of_left
 simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
   (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem eT (n : ℕ) : (aE n).natDegree = n := by
 rw [aE, natDegree_add_eq_left_of_degree_lt]
 · simp
 · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
     (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem aL (n : ℕ) (a : Fin n -> ℂ) :
   (aE n).map (MvPolynomial.eval a) = aa n a := by
 ext j
 by_cases hj : j < n
 · simp [aE, aa, coeff_X_pow, hj.ne,
     Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
 · simp [aE, aa,
     Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def ax (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
 C (MvPolynomial.C (n : ℂ)⁻¹) * (aE n).derivative
theorem aF (n : ℕ) (hn : 0 < n) :
   (ax n).Monic := by
 apply monic_C_mul_of_mul_leadingCoeff_eq_one
 rw [leadingCoeff_derivative, (fM n).leadingCoeff,
   eT, one_mul]
 have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
 simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
   ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem aw (n : ℕ) (a : Fin n -> ℂ) :
   (ax n).map (MvPolynomial.eval a) =
     C (n : ℂ)⁻¹ * (aa n a).derivative := by
 simp only [ax, Polynomial.map_mul, Polynomial.map_C,
   MvPolynomial.eval_C, ← derivative_map, aL]
theorem fO (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
   p % (C a * q) = p % q := by
 rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
 congr 1
 rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def bC (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
 (G.map MvPolynomial.C).comp (aE n) %ₘ ax n
theorem cL (n : ℕ) (hn : 0 < n)
   (G : ℂ[X]) (a : Fin n -> ℂ) :
   (bC n G).map (MvPolynomial.eval a) =
     G.comp (aa n a) % (aa n a).derivative := by
 rw [bC, map_modByMonic _ (aF n hn)]
 have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
   ext j
   simp
 rw [Polynomial.map_comp, hg, aL,
   aw]
 have mo : (C (n : ℂ)⁻¹ * (aa n a).derivative).Monic := by
   rw [← aw n a]
   exact (aF n hn).map (MvPolynomial.eval a)
 rw [modByMonic_eq_mod _ mo]
 exact fO _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem dM (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
   AnalyticOnNhd ℂ
     (fun a : Fin n -> ℂ =>
       (G.comp (aa n a) % (aa n a).derivative).coeff j)
     Set.univ := by
 have h := AnalyticOnNhd.eval_mvPolynomial ((bC n G).coeff j)
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 funext a
 have he := congrArg (fun p : ℂ[X] => p.coeff j)
   (cL n hn G a)
 simpa only [coeff_map] using he.symm
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem dV (V : E -> E) (hV : Differentiable ℂ V) (a : E) :
   ∃ F : ℕ -> ℂ -> E,
     (∀ z, F 0 z = a) /\
     (∀ k, F k 0 = a) /\
     (∀ k, Differentiable ℂ (F k)) /\
     (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
 let A := {f : ℂ -> E // Differentiable ℂ f}
 have hex (f : A) : ∃ g : ℂ -> E, g 0 = a /\ ∀ z, HasDerivAt g (V (f.val z)) z := by
   obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
   exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
 choose g hg0 hg using hex
 let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
 let lr : A := ⟨fun _ => a, differentiable_const a⟩
 let F (k : ℕ) : A := next^[k] lr
 have lt (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k lr
 refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
 · intro k
   cases k with
   | zero => rfl
   | succ k =>
     change (F (k + 1)).val 0 = a
     rw [lt]
     exact hg0 (F k)
 · intro k z
   change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
   rw [lt]
   exact hg (F k) z
theorem dG (V : E -> E) (a : E) (F : ℕ -> ℂ -> E)
   (bR : ∀ z, F 0 z = a) (ch : ∀ k, F k 0 = a)
   (bb : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
   (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (gB : M * r ≤ R)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M) :
   ∀ k z, ‖z‖ ≤ r -> ‖F k z - a‖ ≤ R := by
 intro k
 induction k with
 | zero => simp [bR, hR]
 | succ k ih =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (bb k w).hasDerivWithinAt)
     (fun w hw => aC (F k w) (ih w (by simpa using hw)))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   rw [ch, sub_zero] at H
   exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans gB)
theorem eu (V : E -> E) (a : E) (F : ℕ -> ℂ -> E)
   (bR : ∀ z, F 0 z = a) (ch : ∀ k, F k 0 = a)
   (bb : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
   (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
   (gB : M * r ≤ R)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M)
   (kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R -> ‖V x - V y‖ ≤ L * ‖x - y‖) :
   ∀ k z, ‖z‖ ≤ r -> ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
 have ln := dG V a F bR ch bb r R M hr hR hM gB aC
 intro k
 induction k with
 | zero =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (bb 0 w).hasDerivWithinAt)
     (fun w hw => aC (F 0 w) (ln 0 w (by simpa using hw)))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   simp only [ch, sub_zero] at H
   simpa only [bR, pow_zero, mul_one] using
     H.trans (mul_le_mul_of_nonneg_left hz hM)
 | succ k ih =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
       ((bb (k + 1) w).sub (bb k w)).hasDerivWithinAt)
     (fun w hw => (kY (F (k + 1) w) (F k w)
       (ln (k + 1) w (by simpa using hw)) (ln k w (by simpa using hw))).trans
       (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   simp only [Pi.sub_apply, ch, sub_self, sub_zero] at H
   calc
     _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
     _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
       mul_le_mul_of_nonneg_left hz (by positivity)
     _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem cr (F : ℕ -> ℂ -> E) (a : E)
   (bR : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
   (hq0 : 0 ≤ q) (hq1 : q < 1)
   (aC : ∀ k z, z ∈ s -> ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
   ∃ f : ℂ -> E, TendstoUniformlyOn F f atTop s := by
 have lg : Summable (fun k : ℕ => C * q ^ k) :=
   (summable_geometric_of_lt_one hq0 hq1).mul_left C
 have HU := tendstoUniformlyOn_tsum_nat lg aC
 have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
   tendsto_const_nhds.tendstoUniformlyOn_const s
 have H := HC.add HU
 refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
 convert H using 1
 case e'_6 => funext z; rfl
 funext k z
 simp only [Pi.add_apply]
 rw [Finset.sum_range_sub (fun i => F i z), bR]
 abel
theorem bB (V : E -> E) (hV : Differentiable ℂ V) (a : E)
   (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
   (gB : M * r ≤ R) (fe : L * r < 1)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M)
   (kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R -> ‖V x - V y‖ ≤ L * ‖x - y‖) :
   ∃ f : ℂ -> E, f 0 = a /\
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) /\
     (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
 obtain ⟨F, bR, ch, lX, bb⟩ := dV V hV a
 have lQ := eu V a F bR ch bb r R M L
   hr.le hR hM hL gB aC kY
 obtain ⟨f, HU⟩ := cr F a bR (closedBall (0 : ℂ) r)
   (M * r) (L * r) (mul_nonneg hL hr.le) fe
   (fun k z hz => lQ k z (by simpa using hz))
 have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
 have lX' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
   Eventually.of_forall (fun k => (lX k).differentiableOn)
 have kZ := HL.differentiableOn lX' isOpen_ball
 refine ⟨f, ?_, ?_, ?_⟩
 · have H := HU.tendsto_at (mem_closedBall_self hr.le)
   exact tendsto_nhds_unique H (by simpa only [ch] using
     (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
 · intro z hz
   have HD := (HL.deriv lX' isOpen_ball).tendsto_at hz
   have HD' := HD.comp (tendsto_add_atTop_nat 1)
   have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
   have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
     funext (fun k => (bb k z).deriv)
   change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
   rw [he] at HD'
   have lv : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
   rw [← lv]
   exact (kZ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
 · intro z hz
   have H := (HU.tendsto_at hz).sub_const a |>.norm
   apply le_of_tendsto H
   exact Eventually.of_forall (fun k =>
     dG V a F bR ch bb r R M hr.le hR hM gB aC
       k z (by simpa using hz))
theorem bZ (V : E -> E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
   ∃ r > (0 : ℝ), ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
 obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
 obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
 let R := R₀ / 2
 have hR : 0 < R := by dsimp [R]; positivity
 have ls : closedBall a R ⊆ s := by
   apply Set.Subset.trans _ hRs
   exact closedBall_subset_ball (by dsimp [R]; linarith)
 have kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R ->
     ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
   intro x y hx hy
   simpa only [dist_eq_norm] using hLs.dist_le_mul x
     (ls (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
     (ls (by simpa [mem_closedBall, dist_eq_norm] using hy))
 let M : ℝ := L * R + ‖V a‖
 have hM : 0 ≤ M := by dsimp [M]; positivity
 have aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M := by
   intro x hx
   calc
     ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
     _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
       add_le_add (kY x a hx (by simpa using hR.le)) le_rfl
     _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
 let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have gB : M * r ≤ R := by
   have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
     (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
   change r * (M + 1) ≤ R at H
   nlinarith
 have fe : (L : ℝ) * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
     (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
   change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
   nlinarith
 have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
 obtain ⟨f, hf0, hf, _⟩ := bB V hd a r R M L hr hR.le hM
   L.coe_nonneg gB fe aC kY
 exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Polynomial Metric
namespace EHP
def ar (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def al (n : ℕ) (G : ℂ[X]) (a : Fin n -> ℂ) : Fin n -> ℂ :=
 fun j => (ar G (aa n a)).coeff j
theorem aJ (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ (al n G) Set.univ :=
 AnalyticOnNhd.pi (fun j : Fin n => dM n hn G j)
theorem aP (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
   (ar G p).natDegree < p.natDegree - 1 := by
 have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
 simpa only [ar, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem dF (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n -> ℂ) :
   al n G a ⟨n - 1, by omega⟩ = 0 := by
 apply coeff_eq_zero_of_natDegree_lt
 simpa only [af] using aP G
   (aa n a) (by simpa only [af])
theorem eg (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r ->
       HasDerivAt (fun t => (F t).coeff j) ((ar G (F β)).coeff j) β) := by
 let a₀ : Fin n -> ℂ := Polynomial.toFn n p
 have ha₀ : aa n a₀ = p := by
   subst n
   exact ct p hp
 obtain ⟨r, hr, a, ha0, ha⟩ := bZ (al n G)
   (aJ n (by omega) G) a₀
 have ft (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     HasDerivAt (fun t => a t j) (al n G (a β) j) β := by
   exact (ContinuousLinearMap.proj j : (Fin n -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
 have lV (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
   have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
       HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
     simpa only [dF n hn G] using ft ⟨n - 1, by omega⟩ t ht
   have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
     (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
     (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
   rw [ha0] at H
   have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
     change p.coeff (n - 1) = 0
     simpa only [IsCentered, hd] using hc
   exact H.trans hc0
 refine ⟨r, hr, (fun β => aa n (a β)), ?_, ?_, ?_⟩
 · simpa only [ha0] using ha₀
 · intro β hβ
   exact ⟨az n _, af n _,
     (aG n (by omega) _).mpr (lV β hβ)⟩
 · intro j β hβ
   by_cases hj : j < n
   · simpa only [aq n _ ⟨j, hj⟩, al] using
       ft ⟨j, hj⟩ β hβ
   · have hR : (ar G (aa n (a β))).coeff j = 0 := by
       apply coeff_eq_zero_of_natDegree_lt
       have H := aP G (aa n (a β))
         (by simpa only [af])
       rw [af] at H
       omega
     simp only [ay n _ j (by omega), hR]
     exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem bc (F : ℂ -> ℂ[X]) (R : ℂ[X])
   (φ : ℂ -> ℂ) (φ' β : ℂ) (N : ℕ)
   (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
   (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
   (hφ : HasDerivAt φ φ' β) :
   HasDerivAt (fun t => (F t).eval (φ t))
     (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
 have H := HasDerivAt.fun_sum (u := Finset.range N)
   (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
 simp only [Pi.mul_apply, Pi.pow_apply] at H
 have he : (∑ j ∈ Finset.range N,
     (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
     R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
   rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
     Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
     Finset.sum_mul]
   congr 1
   apply Finset.sum_congr rfl
   intro j hj
   ring
 rw [he] at H
 apply H.congr_of_eventuallyEq
 filter_upwards [hN] with t ht
 exact eval_eq_sum_range' ht (φ t)
theorem db (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (G : ℂ[X])
   (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
   (fs : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ar G (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
   HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
 have hd : (F β).natDegree = n := fs.self_of_nhds
 have hR : (ar G (F β)).natDegree < n + 1 := by
   have H := aP G (F β) (by omega)
   omega
 have H := bc F (ar G (F β)) φ _ β (n + 1)
   (fs.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
 convert H using 1
 have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
   (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
 simpa only [eval_add, eval_mul, eval_comp, ar, add_comm] using he.symm
end EHP
end
section
open Polynomial
namespace EHP
def cq (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
 Polynomial.resultant (ax n)
   (aE n - C (MvPolynomial.C w)) (n - 1) n
def aK (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
 Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem cu (n : ℕ) (a : Fin n -> ℂ) (w : ℂ) :
   MvPolynomial.eval a (cq n w) =
     aK n (aa n a) w := by
 have h₁ := aw n a
 have h₂ : (aE n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
     aa n a - C w := by
   rw [Polynomial.map_sub, aL, Polynomial.map_C, MvPolynomial.eval_C]
 exact (resultant_map_map (ax n)
   (aE n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
     (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem dt (n : ℕ) (w : ℂ) :
   AnalyticOnNhd ℂ (fun a : Fin n -> ℂ => aK n (aa n a) w)
     Set.univ := by
 simpa only [cu] using
   AnalyticOnNhd.eval_mvPolynomial (cq n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
   aK n p w =
     (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
 have hn0 : 0 < p.natDegree := by omega
 have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
 have ci : C (n : ℂ)⁻¹ * p.derivative = as p := by
   simp only [as, hd]
 have fs : (p - C w).natDegree ≤ n := by
   simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
 have H := resultant_eq_prod_eval (as p) (p - C w) n fs
   (IsAlgClosed.splits _)
 rw [aZ p hn0, hd,
   (be p hp hn0).leadingCoeff, one_pow, one_mul] at H
 change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
 rw [ci, H]
 simp only [as, hd, roots_C_mul _ (inv_ne_zero hnc),
   eval_sub, Polynomial.eval_C]
theorem bL (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
   aK n p (p.eval z) = 0 := by
 rw [criticalResultant_eq_product n (by omega) p hp hd]
 apply Multiset.prod_eq_zero
 apply Multiset.mem_map.mpr
 exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem cD (V : ℂ -> E -> E) (f g : ℂ -> E)
   (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (lB : L * r < 1)
   (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
   (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
   (hfg : f 0 = g 0)
   (aC : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
   Set.EqOn f g (closedBall (0 : ℂ) r) := by
 have mw : ContinuousOn f (closedBall (0 : ℂ) r) :=
   fun z hz => (hf z hz).continuousAt.continuousWithinAt
 have mv : ContinuousOn g (closedBall (0 : ℂ) r) :=
   fun z hz => (hg z hz).continuousAt.continuousWithinAt
 have eQ : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
   (mw.sub mv).norm
 obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
   ⟨0, mem_closedBall_self hr⟩ eQ
 have mn : ‖c‖ ≤ r := by simpa using hc
 have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
   (fun z hz => (aC z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
   (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
 simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
 have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
   calc
     _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
     _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left mn (by positivity)
     _ = _ := by ring
 have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
 intro z hzr
 have lM := hmax hzr
 change ‖f z - g z‖ ≤ ‖f c - g c‖ at lM
 rw [hz] at lM
 exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm lM (norm_nonneg _)))
theorem bw (V : E -> E) (a : E)
   (hV : AnalyticAt ℂ V a) (f g : ℂ -> E)
   (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
   (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
   (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
 obtain ⟨L, U, hU, ks⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
 have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
   hf.self_of_nhds.continuousAt.tendsto.eventually (by
     change U ∈ 𝓝 (f 0)
     rw [hf0]
     exact hU)
 have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
   hg.self_of_nhds.continuousAt.tendsto.eventually (by
     change U ∈ 𝓝 (g 0)
     rw [hg0]
     exact hU)
 obtain ⟨ε, hε, jX⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
 let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
 have lB : (L : ℝ) * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
     (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
   change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
   nlinarith
 have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
   jX z (closedBall_subset_ball hre hz)
 have H := cD (fun _ => V) f g r L hr.le
   L.coe_nonneg lB (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
   (hf0.trans hg0.symm) (fun z hz => by
     simpa only [dist_eq_norm] using ks.dist_le_mul (f z) (hb z hz).2.1
       (g z) (hb z hz).2.2)
 exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem aU (V : E -> E) (a : E) (hV : AnalyticAt ℂ V a)
   (f g : ℂ -> E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
   (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
 have kZ : AnalyticOnNhd ℂ f U :=
   (show DifferentiableOn ℂ f U from
     fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lJ : AnalyticOnNhd ℂ g U :=
   (show DifferentiableOn ℂ g U from
     fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 apply kZ.eqOn_of_preconnected_of_eventuallyEq lJ hUc h0
 exact bw V a hV f g
   (Filter.mem_of_superset (hU.mem_nhds h0) hf)
   (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Metric
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
theorem bv (V : E -> E)
   (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
   ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B -> ∃ f : ℂ -> E, f 0 = a /\
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) /\
     (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) /\
     (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
 have hK := isCompact_closedBall (0 : E) (B + 1)
 obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
   (hV.continuousOn.mono (Set.subset_univ _))
 obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
   (hV.fderiv.continuousOn.mono (Set.subset_univ _))
 let M : ℝ := max M₀ 0
 let L : ℝ := max L₀ 0
 have hM : 0 ≤ M := le_max_right _ _
 have hL : 0 ≤ L := le_max_right _ _
 let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have gB : M * r ≤ 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
     (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
   change r * (M + 1) ≤ 1 at H
   nlinarith
 have fe : L * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
     (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
   change r * (2 * (L + 1)) ≤ 1 at H
   nlinarith
 refine ⟨r, hr, M, hM, fun a ha => ?_⟩
 have cK (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
   simp only [mem_closedBall, dist_zero_right]
   calc
     ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
     _ ≤ 1 + B := add_le_add hx ha
     _ = B + 1 := by ring
 have aC (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
   (hM₀ x (cK x hx)).trans (le_max_left _ _)
 have kY (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
     ‖V x - V y‖ ≤ L * ‖x - y‖ := by
   exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
     (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
     (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (cK y hy) (cK x hx)
 obtain ⟨f, hf0, hf, hfb⟩ := bB V
   (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
   gB fe aC kY
 refine ⟨f, hf0, hf, hfb, ?_⟩
 intro z hz
 have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun t ht => (hf t ht).hasDerivWithinAt)
   (fun t ht => aC (f t) (hfb t (ball_subset_closedBall ht)))
   (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
 simpa only [hf0, sub_zero] using H
theorem bK (V : E -> E)
   (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
   ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B -> ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
 obtain ⟨r, hr, _, _, H⟩ := bv V hV B hB
 refine ⟨r, hr, fun a ha => ?_⟩
 obtain ⟨f, h0, hf, _, _⟩ := H a ha
 exact ⟨f, h0, hf⟩
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem bj (V : E -> E) (hV : AnalyticOnNhd ℂ V univ)
   (f g : ℂ -> E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
   (c : ℂ) (hc : c ∈ U)
   (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
   (hfg : f c = g c) : EqOn f g U := by
 have kZ : AnalyticOnNhd ℂ f U :=
   (show DifferentiableOn ℂ f U from
     fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lJ : AnalyticOnNhd ℂ g U :=
   (show DifferentiableOn ℂ g U from
     fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lH : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
   have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
     have H : Continuous (fun z : ℂ => c + z) := by fun_prop
     simpa only [add_zero] using H.tendsto 0
   exact ht.eventually (hU.mem_nhds hc)
 have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
   filter_upwards [lH] with z hz
   simpa only [one_smul, Function.comp_apply] using!
     (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
 have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
   filter_upwards [lH] with z hz
   simpa only [one_smul, Function.comp_apply] using!
     (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
 have H := bw V (f c) (hV (f c) (mem_univ _))
   (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
   (by simp) (by simpa using hfg.symm)
 have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
   have H : Continuous (fun z : ℂ => z - c) := by fun_prop
   simpa only [sub_self] using H.tendsto c
 have H' : f =ᶠ[𝓝 c] g := by
   filter_upwards [H.comp_tendsto ht] with z hz
   change f (c + (z - c)) = g (c + (z - c)) at hz
   have he : c + (z - c) = z := by ring
   simpa only [he] using hz
 exact kZ.eqOn_of_preconnected_of_eventuallyEq lJ hUc hc H'
theorem dS {ι : Type*} (V : E -> E)
   (U : ι -> Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι -> ℂ -> E)
   (hf : ∀ i z, z ∈ U i -> HasDerivAt (f i) (V (f i z)) z)
   (iA : ∀ i j z, z ∈ U i -> z ∈ U j -> f i z = f j z) :
   ∃ g : ℂ -> E, (∀ i, EqOn g (f i) (U i)) /\
     ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
 classical
 let g : ℂ -> E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
 have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
   have H : ∃ j, z ∈ U j := ⟨i, hz⟩
   dsimp [g]
   rw [dif_pos H]
   exact iA H.choose i z H.choose_spec hz
 refine ⟨g, heq, ?_⟩
 intro z hz
 obtain ⟨i, hi⟩ := mem_iUnion.mp hz
 have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
 rw [heq i z hi]
 exact (hf i z hi).congr_of_eventuallyEq H
theorem ek (V : E -> E) (hV : AnalyticOnNhd ℂ V univ)
   (f : ℂ -> E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
   (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
   (aC : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
   (hex : ∀ a : E, ‖a‖ ≤ B -> ∃ g : ℂ -> E, g 0 = a /\
     ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
   ∃ g : ℂ -> E, EqOn g f (ball (0 : ℂ) r) /\
     ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
 classical
 choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (aC c c.property)
 let H : ball (0 : ℂ) r -> ℂ -> E := fun c z => G c (z - c)
 have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
     HasDerivAt (H c) (V (H c z)) z := by
   have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
   simpa only [H, one_smul, Function.comp_apply] using!
     (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
 have bA (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
 have ix (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
   bj V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
     ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
     ⟨mem_ball_self hδ, c.property⟩
     (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (bA c)
 have iA (c d : ball (0 : ℂ) r) (z : ℂ)
     (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
   let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
   have jW : dist (c : ℂ) (d : ℂ) < 2 * δ := by
     have := dist_triangle (c : ℂ) z (d : ℂ)
     rw [dist_comm (c : ℂ) z] at this
     simp only [mem_ball] at hc hd
     linarith
   have hmc : m ∈ ball (c : ℂ) δ := by
     simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
     norm_num
     linarith
   have hmd : m ∈ ball (d : ℂ) δ := by
     simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
     norm_num
     linarith
   have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
   have he := bj V hV (H c) (H d) _
     (isOpen_ball.inter isOpen_ball)
     ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
     (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
     ((ix c ⟨hmc, hmr⟩).trans (ix d ⟨hmd, hmr⟩).symm)
   exact he ⟨hc, hd⟩
 obtain ⟨g, heq, hg⟩ := dS V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
   (fun _ => isOpen_ball) H hH iA
 refine ⟨g, ?_, ?_⟩
 · intro z hz
   exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (bA ⟨z, hz⟩)
 · intro z hz
   apply hg z
   obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
     simpa only [mem_ball, dist_comm, add_comm] using hz)
   exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
     by simpa only [mem_ball, dist_comm] using hcz⟩
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
theorem bx (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
   (aC : ∀ r : ℝ, 0 < r -> r ≤ R -> ∀ f : ℂ -> E, f 0 = a ->
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ->
     ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
   ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
 obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := bZ V hV a
 have hab : ‖a‖ ≤ B := by
   have H := aC (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
     (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
     (mem_ball_self (lt_min hr₀ hR))
   simpa only [hf₀0] using H
 obtain ⟨δ, hδ, hex⟩ := bK V hV B
   ((norm_nonneg a).trans hab)
 have H (k : ℕ) : ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
   induction k with
   | zero =>
     obtain ⟨f, hf0, hf⟩ := hex a hab
     refine ⟨f, hf0, fun z hz => hf z ?_⟩
     apply ball_subset_ball (min_le_left δ R)
     simpa only [Nat.cast_zero, zero_add, one_mul] using hz
   | succ k ih =>
     obtain ⟨f, hf0, hf⟩ := ih
     let r : ℝ := min (((k : ℝ) + 1) * δ) R
     have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
     obtain ⟨g, hgf, hg⟩ := ek V hV f r δ B hr hδ hf
       (aC r hr (min_le_right _ _) f hf0 hf) hex
     refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
     apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
     dsimp [r]
     by_cases hk : ((k : ℝ) + 1) * δ ≤ R
     · rw [min_eq_left hk]
       have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
       push_cast at H ⊢
       nlinarith
     · rw [min_eq_right (le_of_not_ge hk)]
       exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
 obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
 have hkR : R ≤ ((k : ℝ) + 1) * δ := by
   have H := (div_lt_iff₀ hδ).mp hk
   nlinarith
 simpa only [min_eq_right hkR] using H k
theorem bU (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (a : E)
   (aC : ∀ R : ℝ, 0 < R -> R < 1 -> ∃ B : ℝ,
     ∀ r : ℝ, 0 < r -> r ≤ R -> ∀ f : ℂ -> E, f 0 = a ->
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ->
     ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
   ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
 classical
 have hex (R : {r : ℝ // 0 < r /\ r < 1}) :
     ∃ f : ℂ -> E, f 0 = a /\
       ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
   obtain ⟨B, hB⟩ := aC R R.property.1 R.property.2
   exact bx V hV a R B R.property.1 hB
 choose F hF0 hF using hex
 have iA (R S : {r : ℝ // 0 < r /\ r < 1}) (z : ℂ)
     (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
   have nC : 0 < min R.val S.val := lt_min R.property.1 S.property.1
   have heq := aU V a (hV a (mem_univ _)) (F R) (F S)
     (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
     (mem_ball_self nC)
     (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
     (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
   exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
 obtain ⟨f, heq, hf⟩ := dS V
   (fun R : {r : ℝ // 0 < r /\ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
   F hF iA
 refine ⟨f, ?_, ?_⟩
 · let R : {r : ℝ // 0 < r /\ r < 1} := ⟨1 / 2, by norm_num⟩
   exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
 · intro z hz
   have hz1 : ‖z‖ < 1 := by simpa using hz
   let R : {r : ℝ // 0 < r /\ r < 1} :=
     ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
   exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)
end EHP
end
section
open Polynomial
namespace EHP
def aX (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
 C (MvPolynomial.C (n : ℂ)⁻¹) *
   ((G.map MvPolynomial.C).comp (aE n) /ₘ ax n)
theorem aY (n : ℕ) (hn : 0 < n)
   (G : ℂ[X]) (a : Fin n -> ℂ) :
   (aX n G).map (MvPolynomial.eval a) =
     G.comp (aa n a) / (aa n a).derivative := by
 rw [aX, Polynomial.map_mul, Polynomial.map_C,
   MvPolynomial.eval_C, map_divByMonic _ (aF n hn)]
 have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
   ext j
   simp
 rw [Polynomial.map_comp, hg, aL,
   aw]
 have mo : (C (n : ℂ)⁻¹ * (aa n a).derivative).Monic := by
   rw [← aw n a]
   exact (aF n hn).map (MvPolynomial.eval a)
 rw [divByMonic_eq_div _ mo, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
   inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem bS (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
     Set.univ := by
 induction Q using Polynomial.induction_on' with
 | add p q hp hq =>
     simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
 | monomial j a =>
     have ha := AnalyticOnNhd.eval_continuousLinearMap
       (ContinuousLinearMap.fst ℂ (Fin n -> ℂ) ℂ) a
     have hz : AnalyticOnNhd ℂ (fun x : (Fin n -> ℂ) × ℂ => x.2) Set.univ :=
       fun x _ => (ContinuousLinearMap.snd ℂ (Fin n -> ℂ) ℂ).analyticAt x
     simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem cU (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ =>
       (G.comp (aa n x.1) /
         (aa n x.1).derivative).eval x.2) Set.univ := by
 simpa only [aY n hn G] using
   bS n (aX n G)
end EHP
end
section
open Polynomial Metric
namespace EHP
def av (n : ℕ) (G : ℂ[X]) (x : (Fin n -> ℂ) × ℂ) :
   (Fin n -> ℂ) × ℂ :=
 (al n G x.1,
   (G.comp (aa n x.1) /
     (aa n x.1).derivative).eval x.2)
theorem bd (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ (av n G) Set.univ := by
 have ha : AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ => al n G x.1) Set.univ :=
   (aJ n hn G).comp
     (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n -> ℂ) ℂ).analyticAt x)
     (Set.mapsTo_univ _ _)
 exact ha.prod (cU n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
   (hp : p.Monic) (hd : p.natDegree = n) :
   aa n (Polynomial.toFn n p) = p := by
 subst n
 exact ct p hp
theorem dK (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
   (F : ℂ -> ℂ[X]) (r : ℝ) (hr : 0 < r)
   (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) r ->
     HasDerivAt (fun t => (F t).coeff j) ((ar G (F β)).coeff j) β)
   (z : ℂ) :
   ∃ ρ > (0 : ℝ), ρ ≤ r /\ ∃ φ : ℂ -> ℂ, φ 0 = z /\
     ∀ β ∈ ball (0 : ℂ) ρ,
       HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     HasDerivAt a (al n G (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, iJ β hβ] using! aQ j β hβ
 obtain ⟨s, hs, γ, hγ0, hγ⟩ := bZ (av n G)
   (bd n (by omega) G) (a 0, z)
 let ρ : ℝ := min r s
 have hρ : 0 < ρ := lt_min hr hs
 have hρr : ρ ≤ r := min_le_left _ _
 have hρs : ρ ≤ s := min_le_right _ _
 have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
   apply aU (al n G) (a 0)
     (aJ n (by omega) G (a 0) (Set.mem_univ _))
     a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
     (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
   · intro β hβ
     exact ha β (ball_subset_ball hρr hβ)
   · intro β hβ
     exact (hγ β (ball_subset_ball hρs hβ)).fst
   · rfl
   · simpa only [hγ0]
 refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
 · simpa only [hγ0]
 · intro β hβ
   have H := (hγ β (ball_subset_ball hρs hβ)).snd
   change HasDerivAt (fun β => (γ β).2)
     ((G.comp (aa n (γ β).1) /
       (aa n (γ β).1).derivative).eval (γ β).2) β at H
   have he : a β = (γ β).1 := heq hβ
   rwa [← he, iJ β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial
namespace EHP
theorem ea (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
   (F H : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (hH : ∀ β ∈ U, (H β).Monic /\ (H β).natDegree = n)
   (hdF : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ar G (F β)).coeff j) β)
   (hdH : ∀ j β, β ∈ U -> HasDerivAt (fun t => (H t).coeff j)
     ((ar G (H β)).coeff j) β)
   (bR : F 0 = H 0) : Set.EqOn F H U := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 let b : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (H β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have mX (β : ℂ) (hβ : β ∈ U) : aa n (b β) = H β :=
   monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
 have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (al n G (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, iJ β hβ] using! hdF j β hβ
 have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (al n G (b β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, mX β hβ] using! hdH j β hβ
 have hba : b 0 = a 0 := by simp only [a, b, bR]
 have heq := aU (al n G) (a 0)
   (aJ n (by omega) G (a 0) (Set.mem_univ _))
   a b U hU hUc h0 ha hb rfl hba
 intro β hβ
 rw [← iJ β hβ, ← mX β hβ, heq hβ]
end EHP
end
section
open Polynomial
namespace EHP
theorem dm (n : ℕ) (a : Fin n -> ℂ) :
   Polynomial.toFn n (aa n a) = a := by
 funext j
 exact aq n a j
theorem cd (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
   (a : ℂ -> Fin n -> ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
   (h0 : 0 ∈ U) (bA : IsCentered (aa n (a 0)))
   (ha : ∀ β ∈ U, HasDerivAt a (al n G (a β)) β) :
   (∀ β ∈ U, IsCentered (aa n (a β))) /\
   (∀ j β, β ∈ U -> HasDerivAt (fun t => (aa n (a t)).coeff j)
     ((ar G (aa n (a β))).coeff j) β) := by
 have ft (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
     HasDerivAt (fun t => a t j) (al n G (a β) j) β :=
   (ContinuousLinearMap.proj j : (Fin n -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
 constructor
 · intro β hβ
   apply (aG n (by omega) _).mpr
   have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
     simpa only [dF n hn G] using ft ⟨n - 1, by omega⟩ t ht
   have H := hU.is_const_of_deriv_eq_zero hUc
     (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
     (fun t ht => (hd0 t ht).deriv) hβ h0
   exact H.trans ((aG n (by omega) _).mp bA)
 · intro j β hβ
   by_cases hj : j < n
   · simpa only [aq n _ ⟨j, hj⟩, al] using
       ft ⟨j, hj⟩ β hβ
   · have hR : (ar G (aa n (a β))).coeff j = 0 := by
       apply coeff_eq_zero_of_natDegree_lt
       have H := aP G (aa n (a β))
         (by simpa only [af])
       rw [af] at H
       omega
     simp only [ay n _ j (by omega), hR]
     exact hasDerivAt_const β _
end EHP
end
section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem bn {β w : ℂ} (hw : 1 - β * w ≠ 0) :
   HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
 have h := (hasDerivAt_const β w).div
   ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 all_goals first | rfl | (simp only [mobius, Pi.sub_apply, Pi.div_apply, id]; field_simp [hw]; ring)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem cs (f : ℂ -> ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
   (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
   (hf0 : f 0 = w) (eb : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
   Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
 apply aU (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
   f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
   (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
 · intro β hβ
   exact bn (eb β hβ)
 · exact hf0
 · simp [mobius]
theorem cw (β w : ℂ)
   (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
 have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
 have ci : ‖β * w‖ < 1 := by
   rw [norm_mul]
   nlinarith [norm_nonneg β]
 intro he
 have hm : β * w = 1 := (sub_eq_zero.mp he).symm
 rw [hm, norm_one] at ci
 exact lt_irrefl _ ci
theorem eV (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) /\
     ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r /\ ∃ φ : ℂ -> ℂ, φ 0 = z /\
       (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) /\
       (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
 obtain ⟨r, hr, F, hF0, hF, aQ⟩ := eg n hn (X ^ 2) p hp hd hc
 refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
 · simpa only [ar, pow_comp, X_comp, ad] using aQ
 · intro z
   obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := dK n hn (X ^ 2) F r hr
     (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) aQ z
   let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
   have hρ : 0 < ρ := by dsimp [ρ]; positivity
   have hρs : ρ ≤ s := min_le_left _ _
   have hρr : ρ ≤ r := hρs.trans hsr
   have iz (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
       HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
     have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
     have eC : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
       Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
     simpa only [eval_pow, Polynomial.eval_X] using db F φ (X ^ 2) β n hn
       eC (fun j => aQ j β hb) (hφ β (ball_subset_ball hρs hβ))
   refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
   · intro β hβ
     simpa only [pow_comp, X_comp, deformationQuotient] using
       hφ β (ball_subset_ball hρs hβ)
   · apply cs (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ iz
     · simp only [hF0, hφ0]
     · intro β hβ
       apply cw
       have H : ‖β‖ < ρ := by simpa using hβ
       exact H.trans_le (min_le_right _ _)
end EHP
end
section
namespace EHP
theorem dd (A f : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hA : AnalyticAt ℂ A 0)
   (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
   ∀ z ∈ U, f z = 0 := by
 let V : ℂ × ℂ -> ℂ × ℂ := fun x => (1, A x.1 * x.2)
 have hV : AnalyticAt ℂ V (0, 0) := by
   have nb : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
     hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
   exact analyticAt_const.prod (nb.mul
     ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
 have H := aU V (0, 0) hV
   (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
   (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
   (fun z _ => by simpa only [V, mul_zero] using!
     (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
   (by simp only [hf0]) rfl
 intro z hz
 exact congrArg Prod.snd (H hz)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem co (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ =>
       (G.comp (aa n x.1) /
         (aa n x.1).derivative).derivative.eval x.2) Set.univ := by
 have H := bS n (aX n G).derivative
 simpa only [← derivative_map, aY n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem dg (m : ℕ) (p q : ℂ[X]) :
   Polynomial.derivative^[m] (p + q) =
     Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
 induction m with
 | zero => rfl
 | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem dA (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (p * q)).eval z =
     (Polynomial.derivative^[m] p).eval z * q.eval z +
       (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
 classical
 rw [iterate_derivative_mul]
 simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
 have hs : ({0, 1} : Fs ℕ) ⊆ Finset.range (m + 1) := by
   intro j hj
   simp only [Finset.mem_insert, Finset.mem_singleton] at hj
   rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
 rw [← Finset.sum_subset hs]
 · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
 · intro j hj hnot
   have hjm : j ≤ m := by simpa using hj
   have hj2 : 2 ≤ j := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     omega
   rw [hp (m - j) (by omega)]
   simp
theorem ev (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j, 1 ≤ j -> j < m -> (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (p ^ 2)).eval z =
     2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
 classical
 rw [pow_two, iterate_derivative_mul]
 simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
 have hs : ({0, m} : Fs ℕ) ⊆ Finset.range (m + 1) := by
   intro j hj
   simp only [Finset.mem_insert, Finset.mem_singleton] at hj
   rcases hj with rfl | rfl <;> simp
 rw [← Finset.sum_subset hs]
 · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
     Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
     Nat.choose_self, Nat.sub_self, eval_one]
   ring
 · intro j hj hnot
   have hjm : j ≤ m := by simpa using hj
   have hj0 : j ≠ 0 := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     exact hnot.1
   have ot : j ≠ m := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     exact hnot.2
   rw [hp j (by omega) (by omega)]
   simp
theorem fg (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j, 1 ≤ j -> j < m -> (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (ad p)).eval z +
       (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
     (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
       (Polynomial.derivative^[m] p).eval z := by
 have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
   (fV p)
 rw [dg, eval_add,
   ev p z m hm hp,
   dA p.derivative (deformationQuotient p) z m hm] at H
 · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
       Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
   rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
   linear_combination -H
 · intro j hj
   have he : Polynomial.derivative^[j] p.derivative =
       Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
   rw [he]
   exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem dp (F : ℂ -> ℂ[X]) (R : ℂ[X])
   (φ : ℂ -> ℂ) (φ' β : ℂ) (N m : ℕ)
   (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
   (hφ : HasDerivAt φ φ' β) :
   HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
     ((Polynomial.derivative^[m] R).eval (φ β) +
       (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
 have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
   filter_upwards [hN] with t ht
   exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
 have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
   (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
 have dC (j : ℕ) : HasDerivAt
     (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
     ((Polynomial.derivative^[m] R).coeff j) β := by
   simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
     (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
 have H := bc (fun t => Polynomial.derivative^[m] (F t))
   (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => dC j) hφ
 simpa only [Function.iterate_succ_apply'] using H
theorem ez (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (fs : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (kX : ∀ j, 1 ≤ j -> j < m ->
     (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
   HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
     ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
       (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
 have hd : (F β).natDegree = n := fs.self_of_nhds
 have hR : (ad (F β)).natDegree < n + 1 := by
   have H := dj (F β) (by omega)
   omega
 have H := dp F (ad (F β)) φ _ β (n + 1) m
   (fs.mono (fun t ht => by omega)) hR hF hφ
 rwa [fg (F β) (φ β) m hm kX] at H
theorem cy (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (M : ℕ) (bR : ∀ j, 1 ≤ j -> j ≤ M ->
     (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
   ∀ m, 1 ≤ m -> m ≤ M -> ∀ β ∈ U,
     (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha : AnalyticOnNhd ℂ a U := by
   apply AnalyticOnNhd.pi
   intro j
   exact (show DifferentiableOn ℂ (fun t => a t j) U from
     fun β hβ => (aQ j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have hφa : AnalyticOnNhd ℂ φ U :=
   (show DifferentiableOn ℂ φ U from
     fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have iz : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
   have H := (bS n (aE n)).comp (ha.prod hφa)
     (Set.mapsTo_univ _ _)
   simp only [aL] at H
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change (aa n (a β)).eval (φ β) = (F β).eval (φ β)
   rw [iJ β hβ]
 have hQ : AnalyticOnNhd ℂ
     (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
   have H := (co n (by omega) (X ^ 2)).comp
     (ha.prod hφa) (Set.mapsTo_univ _ _)
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change ((X ^ 2).comp (aa n (a β)) /
     (aa n (a β)).derivative).derivative.eval (φ β) = _
   simp only [iJ β hβ, pow_comp, X_comp, deformationQuotient]
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
   intro hm hMm
   have hA : AnalyticAt ℂ
       (fun β => 2 * (F β).eval (φ β) -
         (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
     ((analyticOnNhd_const.mul iz).sub (analyticOnNhd_const.mul hQ)) 0 h0
   apply dd _ _ U hU hUc h0 hA _ (bR m hm hMm)
   intro β hβ
   exact ez n hn F φ β m hm
     (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
     (fun j => aQ j β hβ) (hφ β hβ)
     (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem bg (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
   ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
     (F β).derivative.rootMultiplicity (φ β) := by
 let M := (F 0).derivative.rootMultiplicity (φ 0)
 have bR (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
     (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
   have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
     (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
   change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
   rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
   exact H
 have H := cy n hn F φ U hU hUc h0 hF aQ hφ M bR
 intro β hβ
 by_cases hM : M = 0
 · change M ≤ _
   simp only [hM, Nat.zero_le]
 · have nB : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
     rw [(hF β hβ).2]
     omega)
   have oj := lt_rootMultiplicity_of_isRoot_iterate_derivative
     (p := (F β).derivative) (t := φ β) (n := M - 1) nB (fun j hj => by
       change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
       rw [← Function.iterate_succ_apply]
       exact H (j + 1) (by omega) (by omega) β hβ)
   change M ≤ _
   omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem ck (p q : ℂ[X]) (f : ℂ -> ℂ)
   (hd : p.natDegree = q.natDegree)
   (bM : Set.InjOn f {z | z ∈ p.roots})
   (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
   p.roots.map f = q.roots := by
 classical
 apply Multiset.eq_of_le_of_card_le
 · apply Multiset.le_iff_count.mpr
   intro w
   by_cases hw : w ∈ p.roots.map f
   · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
     rw [Multiset.count_map_eq_count f p.roots bM z hz, count_roots, count_roots]
     exact hm z hz
   · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
 · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
     ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem cj (S : Fs ℂ) (φ : ℂ -> ℂ -> ℂ)
   (bR : ∀ z ∈ S, φ z 0 = z) (eQ : ∀ z ∈ S, ContinuousAt (φ z) 0) :
   ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
 classical
 have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β -> z = w := by
   apply (eventually_all_finset S).mpr
   intro z hz
   apply (eventually_all_finset S).mpr
   intro w hw
   by_cases hzw : z = w
   · exact Eventually.of_forall (fun _ _ => hzw)
   · have Hne := ((eQ z hz).ne_iff_eventually_ne (eQ w hw)).mp
       (by simpa only [bR z hz, bR w hw] using hzw)
     filter_upwards [Hne] with β hβ
     exact fun h => False.elim (hβ h)
 exact H
theorem cP (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) /\
     ∀ᶠ β in 𝓝 (0 : ℂ),
       (F β).derivative.roots.map (F β).eval =
         p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
 classical
 obtain ⟨r, hr, F, hF0, hF, aQ, hsource⟩ := eV n hn p hp hd hc
 choose ρ hρ hρr φ hφ0 hφ cB using hsource
 let S := p.derivative.roots.toFinset
 have eQ (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
 have bM := cj S φ
   (fun z _ => hφ0 z) (fun z _ => eQ z)
 have mz : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
   (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
 refine ⟨r, hr, F, hF0, hF, aQ, ?_⟩
 filter_upwards [bM, mz, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
 have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
     p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
   have H := bg n hn F (φ z)
     (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
     (mem_ball_self (hρ z))
     (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
       (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
     (fun j t ht => aQ j t (ball_subset_ball (hρr z) ht)) (hφ z)
     β (hballsβ z (by simpa [S] using hz))
   simpa only [hF0, hφ0 z] using H
 have lO := ck p.derivative (F β).derivative
   (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
   (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
 rw [← lO, Multiset.map_map]
 apply Multiset.map_congr rfl
 intro z hz
 exact cB z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem eM (s : Ms ℂ) (f : ℂ -> ℂ -> ℂ) (U : Set ℂ)
   (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
   AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
 induction s using Multiset.induction_on with
 | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
     (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
 | @cons z s ih =>
   have hz := hf z (Multiset.mem_cons_self _ _)
   have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
   simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem dh (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β) :
   ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
     (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
 obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := cP n hn
   (F 0) (hF 0 h0).1 (hF 0 h0).2 bA
 obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
 let ρ : ℝ := min r ε
 have hρ : 0 < ρ := lt_min hr hε
 have lA : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
 have ma : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
 have heq := ea n (by omega) (X ^ 2) F H
   (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
   (fun β hβ => hF β (ma hβ))
   (fun β hβ => ⟨(hH β (lA hβ)).1, (hH β (lA hβ)).2.1⟩)
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad]
       using (aQ j β (ma hβ)))
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad]
       using (hdH j β (lA hβ))) hH0.symm
 filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
 rw [heq hβ]
 exact hcvβ
theorem cv (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (eb : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
   (w : ℂ) :
   ∀ β ∈ U, aK n (F β) w =
     ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha : AnalyticOnNhd ℂ a U := by
   apply AnalyticOnNhd.pi
   intro j
   exact (show DifferentiableOn ℂ (fun t => a t j) U from
     fun β hβ => (aQ j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have hl : AnalyticOnNhd ℂ (fun β => aK n (F β) w) U := by
   have H := (dt n w).comp ha (Set.mapsTo_univ _ _)
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change aK n (aa n (a β)) w = _
   rw [iJ β hβ]
 have hr : AnalyticOnNhd ℂ
     (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
   apply eM
   intro z hz
   apply AnalyticOnNhd.sub _ analyticOnNhd_const
   exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
     fun β hβ => (bn (eb β hβ z hz)).differentiableAt.differentiableWithinAt
     ).analyticOnNhd hU
 apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
 have hcv := dh n hn F U hU h0 hF bA aQ
 filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
 rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
 have H := congrArg (fun s : Ms ℂ => (s.map (fun v => v - w)).prod) hcvβ
 simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (eb : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
   (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
   ∃ z, IsCriticalPoint (F 0) z /\ (F β).eval ζ = mobius β ((F 0).eval z) := by
 have H := cv n hn F U hU hUc h0 hF bA aQ eb
   ((F β).eval ζ) β hβ
 rw [bL n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
 obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
 refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
 exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
theorem bV (β v : ℂ) (r : ℝ)
   (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
   1 - r ≤ ‖1 - β * v‖ := by
 have H : ‖β * v‖ ≤ r := by
   rw [norm_mul]
   exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
 have H' := norm_sub_norm_le (1 : ℂ) (β * v)
 simp only [norm_one] at H'
 linarith
theorem iq (β v : ℂ) (r : ℝ) (hr : r < 1)
   (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
   ‖mobius β v‖ ≤ 1 / (1 - r) := by
 have hd := bV β v r hβ hv
 have hp : 0 < 1 - r := by linarith
 have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
 simp only [mobius, norm_div]
 exact div_le_div₀ zero_le_one hv hp hd
theorem dr (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (bR : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
   ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ -> ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
 have eb (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
     1 - β * (F 0).eval z ≠ 0 := by
   have hcv := bR z ((mem_roots (derivative_ne_zero.mpr
     (by rw [(hF 0 h0).2]; omega))).mp hz)
   have H := bV β ((F 0).eval z) r
     (by simpa using hUr hβ) hcv
   exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
 intro β hβ ζ hζ
 obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
   bA aQ eb β hβ ζ hζ
 rw [he]
 exact iq β ((F 0).eval z) r hr (by simpa using hUr hβ) (bR z hz)
theorem cF (n : ℕ) (hn : 2 ≤ n)
   (r : ℝ) (hr : r < 1) :
   ∃ B : ℝ, ∀ (F : ℂ -> ℂ[X]) (U : Set ℂ),
     IsOpen U -> IsPreconnected U -> 0 ∈ U ->
     (∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) ->
     (∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) ->
     (∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1) ->
     U ⊆ closedBall (0 : ℂ) r -> ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
 obtain ⟨B, hB⟩ := bN n hn (1 / (1 - r))
 refine ⟨B, ?_⟩
 intro F U hU hUc h0 hF aQ bR hUr β hβ
 apply hB
 have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
 change IsCentered (aa n (Polynomial.toFn n (F β))) /\ _
 rw [heq]
 exact ⟨(hF β hβ).2.2, dr n hn F U hU hUc h0
   (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 aQ bR r hr hUr β hβ⟩
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem exists_global_mobius_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1) :
   ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) := by
 let a₀ : Fin n -> ℂ := Polynomial.toFn n p
 have ha₀ : aa n a₀ = p :=
   monicFromCoefficients_toFn_of_degree p n hp hd
 have hex := bU (al n (X ^ 2))
   (aJ n (by omega) (X ^ 2)) a₀
 obtain ⟨a, ha0, ha⟩ := hex (by
   intro R hR hR1
   obtain ⟨B, hB⟩ := cF n hn R hR1
   refine ⟨B, ?_⟩
   intro r hr hrR f hf0 hf
   let F : ℂ -> ℂ[X] := fun β => aa n (f β)
   have bR : F 0 = p := by simp only [F, hf0, ha₀]
   obtain ⟨hcen, aQ⟩ := cd n hn (X ^ 2) f
     (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr)
     (by simpa only [hf0, ha₀]) hf
   have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
       (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β) :=
     ⟨az n _, af n _, hcen β hβ⟩
   have aQ' : ∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β := by
     simpa only [F, ar, pow_comp, X_comp, ad] using aQ
   have H := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
     (mem_ball_self hr) hF aQ' (by simpa only [bR])
     ((ball_subset_ball hrR).trans ball_subset_closedBall)
   simpa only [F, dm] using H)
 obtain ⟨bA, aQ⟩ := cd n hn (X ^ 2) a
   (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
   (mem_ball_self zero_lt_one) (by simpa only [ha0, ha₀]) ha
 refine ⟨fun β => aa n (a β), ?_, ?_, ?_⟩
 · simpa only [ha0] using ha₀
 · intro β hβ
   exact ⟨az n _, af n _, bA β hβ⟩
 · simpa only [ar, pow_comp, X_comp, ad] using aQ
end EHP
end
end
section
noncomputable section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def kx (n : ℕ) : ℂ[X] := X ^ n - 1
def bi (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
   z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
   (kx n).eval z = z ^ n - 1 := by simp [kx]
@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
   (bi n z₀ v).eval z = (z - z₀) ^ n - v := by
 simp [bi]
end EHP
end
section
open Polynomial
namespace EHP
theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
   (p.comp (X + C a)).Monic := by
 change (p.comp (X + C a)).leadingCoeff = 1
 rw [← taylor_apply, leadingCoeff_taylor]
 exact hp
theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
   (p.comp (X + C a)).natDegree = p.natDegree := by
 rw [← taylor_apply, natDegree_taylor]
theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
   (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
 have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
   simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
 rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
   (monic_comp_translate p hp a), hr,
   (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
 simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
   Multiset.sum_replicate, nsmul_eq_mul]
 rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
 ring
end EHP
end
section
namespace EHP
theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
   1 - β * w ≠ 0 := by
 intro h
 have hm : β * w = 1 := (sub_eq_zero.mp h).symm
 have hlt : ‖β * w‖ < 1 := by
   rw [norm_mul]
   exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
 simp [hm] at hlt
theorem jS {β w : ℂ} (hw : 1 - β * w ≠ 0) :
   mobius (-β) (mobius β w) = w := by
 have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
   dsimp [mobius]
   field_simp
   ring
 rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem jq (z : ℂ) :
   ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
 simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
   Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
 ring
theorem cf (β u : ℂ) :
   ‖u‖ = ‖1 + β * u‖ ↔
     (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
 rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
   jq, norm_mul, mul_pow]
 constructor <;> intro h <;> nlinarith
theorem iV (β : ℂ) (hβ : ‖β‖ < 1) :
   mobius β '' {w : ℂ | ‖w‖ = 1} =
     {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
 ext u
 constructor
 · rintro ⟨w, hw, rfl⟩
   apply (cf β (mobius β w)).mp
   have hd := mobius_denominator_ne_zero hβ hw.le
   have he : mobius β w = w * (1 + β * mobius β w) := by
     have kK : mobius β w * (1 - β * w) = w := by
       exact div_mul_cancel₀ w hd
     linear_combination kK
   calc
     ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
     _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
 · intro h
   have he := (cf β u).mpr h
   have hd : 1 + β * u ≠ 0 := by
     intro hz
     have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
     simp [hu] at hz
   refine ⟨mobius (-β) u, ?_, ?_⟩
   · dsimp [mobius]
     rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
   · simpa using jS (β := -β) (w := u) (by simpa using hd)
end EHP
end
section
noncomputable section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
theorem gD (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (f : ℂ -> E) (U : Set ℂ)
   (hU : IsOpen U) (hconv : Convex ℝ U) (ξ : ℂ) (hξ : ξ ∈ closure U)
   (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
   (ε B : ℝ) (hε : 0 < ε)
   (aC : ∀ z ∈ U ∩ ball ξ ε, ‖f z‖ ≤ B) :
   ∃ W : Set ℂ, ∃ g : ℂ -> E, IsOpen W /\ ξ ∈ W /\
     EqOn g f (U ∩ W) /\ ∀ z ∈ W, HasDerivAt g (V (g z)) z := by
 obtain ⟨δ, hδ, hex⟩ := bK V hV (max B 0) (le_max_right _ _)
 obtain ⟨c, hcU, jW⟩ := Metric.mem_closure_iff.mp hξ (min ε δ) (lt_min hε hδ)
 have hcε : c ∈ ball ξ ε := by
   rw [mem_ball, dist_comm]
   exact jW.trans_le (min_le_left _ _)
 obtain ⟨G, hG0, hG⟩ := hex (f c) ((aC c ⟨hcU, hcε⟩).trans (le_max_left _ _))
 let g : ℂ -> E := fun z => G (z - c)
 have hg (z : ℂ) (hz : z ∈ ball c δ) : HasDerivAt g (V (g z)) z := by
   have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
   simpa only [g, Function.comp_def, one_smul] using!
     (hG (z - c) hz').scomp z ((hasDerivAt_id z).sub_const c)
 refine ⟨ball c δ, g, isOpen_ball, jW.trans_le (min_le_right _ _), ?_, hg⟩
 apply bj V hV g f (U ∩ ball c δ)
   (hU.inter isOpen_ball) (hconv.inter (convex_ball c δ)).isPreconnected
   c ⟨hcU, mem_ball_self hδ⟩
   (fun z hz => hg z hz.2) (fun z hz => hf z hz.1)
 simpa only [g, sub_self] using hG0
end EHP
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology BigOperators
namespace EHP
theorem gp (S : Fs ℂ) (v : ℂ -> ℂ) (ξ : ℂ)
   (eb : ∀ ζ ∈ S, 1 - ξ * v ζ ≠ 0) :
   ∃ M : ℝ, ∀ᶠ β in 𝓝 ξ, ∀ ζ ∈ S, ‖mobius β (v ζ)‖ ≤ M := by
 let M : ℝ := ∑ ζ ∈ S, (‖mobius ξ (v ζ)‖ + 1)
 refine ⟨M, (eventually_all_finset S).mpr ?_⟩
 intro ζ hζ
 have hc := (bn (eb ζ hζ)).continuousAt.norm
 have H := hc.eventually_lt_const (by linarith : ‖mobius ξ (v ζ)‖ < ‖mobius ξ (v ζ)‖ + 1)
 filter_upwards [H] with β hβ
 exact hβ.le.trans (Finset.single_le_sum (f := fun η => ‖mobius ξ (v η)‖ + 1)
   (fun η _ => by positivity) hζ)
theorem fY (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (ξ : ℂ) (hξ : ‖ξ‖ = 1)
   (eb : ∀ ζ, IsCriticalPoint (F 0) ζ -> 1 - ξ * (F 0).eval ζ ≠ 0) :
   ∃ W : Set ℂ, ∃ a : ℂ -> Fin n -> ℂ, IsOpen W /\ ξ ∈ W /\
     EqOn a (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) 1 ∩ W) /\
     AnalyticOnNhd ℂ a W /\
     ∀ β ∈ W, HasDerivAt a (al n (X ^ 2) (a β)) β := by
 classical
 have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
 have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
 let S := (F 0).derivative.roots.toFinset
 have iw (ζ : ℂ) : ζ ∈ S ↔ IsCriticalPoint (F 0) ζ := by
   simp only [S, Multiset.mem_toFinset, mem_roots hne, IsRoot, IsCriticalPoint]
 obtain ⟨M, hM⟩ := gp S (F 0).eval ξ
   (fun ζ hζ => eb ζ ((iw ζ).mp hζ))
 obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.mp hM
 obtain ⟨B, hB⟩ := bN n hn M
 let a₀ : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have lw (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) : aa n (a₀ β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
 have oq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) :
     HasDerivAt a₀ (al n (X ^ 2) (a₀ β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, ar, pow_comp, X_comp,
     lw β hβ, ad] using! aQ j β hβ
 have aC (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1 ∩ ball ξ ε) : ‖a₀ β‖ ≤ B := by
   apply hB
   change IsCentered (aa n (a₀ β)) /\ _
   rw [lw β hβ.1]
   refine ⟨(hF β hβ.1).2.2, ?_⟩
   intro ζ hζ
   obtain ⟨η, hη, heq⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
     isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
     (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 aQ
     (fun t ht η hη => mobius_denominator_ne_zero (by simpa using ht)
       (hcv η ((mem_roots hne).mp hη))) β hβ.1 ζ hζ
   rw [heq]
   exact hεM hβ.2 η ((iw η).mpr hη)
 have mW : ξ ∈ closure (ball (0 : ℂ) 1) := by
   rw [closure_ball (0 : ℂ) one_ne_zero]
   simp only [mem_closedBall, dist_zero_right, hξ, le_refl]
 obtain ⟨W, a, hW, hξW, heq, ha⟩ := gD
   (al n (X ^ 2)) (aJ n (by omega) (X ^ 2))
   a₀ (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1) ξ mW oq ε B hε aC
 refine ⟨W, a, hW, hξW, heq, ?_, ha⟩
 exact (show DifferentiableOn ℂ a W from
   fun β hβ => (ha β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hW
end EHP
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_mobius_boundary_polynomial (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (ξ : ℂ) (hξ : ‖ξ‖ = 1)
   (eb : ∀ ζ, IsCriticalPoint (F 0) ζ -> 1 - ξ * (F 0).eval ζ ≠ 0) :
   ∃ p : ℂ[X], p.Monic /\ p.natDegree = n /\ IsCentered p /\
     Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
       (𝓝 (Polynomial.toFn n p)) := by
 obtain ⟨W, a, hW, hξW, heq, han, _⟩ :=
   fY n hn F hF aQ hcv ξ hξ eb
 have nJ : (fun β => Polynomial.toFn n (F β)) =ᶠ[𝓝[ball (0 : ℂ) 1] ξ] a := by
   filter_upwards [show W ∈ 𝓝[ball (0 : ℂ) 1] ξ from nhdsWithin_le_nhds (hW.mem_nhds hξW),
     self_mem_nhdsWithin] with β hβW hβ
   exact (heq ⟨hβ, hβW⟩).symm
 have gP : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (a ξ)) :=
   ((han ξ hξW).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' nJ.symm
 haveI : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
   rw [closure_ball (0 : ℂ) one_ne_zero]
   simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
 have lV : a ξ ⟨n - 1, by omega⟩ = 0 := by
   apply tendsto_nhds_unique ((continuous_apply ⟨n - 1, by omega⟩).tendsto (a ξ) |>.comp gP)
   apply tendsto_const_nhds.congr'
   filter_upwards [self_mem_nhdsWithin] with β hβ
   change 0 = (F β).coeff (n - 1)
   have H := (hF β hβ).2.2
   simpa only [IsCentered, (hF β hβ).2.1] using H.symm
 refine ⟨aa n (a ξ), az n _,
   af n _, (aG n (by omega) _).mpr lV, ?_⟩
 simpa only [dm] using gP
end EHP
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem boundary_critical_resultant (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (ξ : ℂ) (hξ : ‖ξ‖ = 1)
   (eb : ∀ ζ, IsCriticalPoint (F 0) ζ -> 1 - ξ * (F 0).eval ζ ≠ 0)
   (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
   (gP : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
     (𝓝 (Polynomial.toFn n p))) (w : ℂ) :
   aK n p w =
     ((F 0).derivative.roots.map (fun ζ => mobius ξ ((F 0).eval ζ) - w)).prod := by
 have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
 have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
 have hnb : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
   rw [closure_ball (0 : ℂ) one_ne_zero]
   simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
 have lw := monicFromCoefficients_toFn_of_degree p n hp hd
 have hl₀ := ((dt n w) (Polynomial.toFn n p)
   (mem_univ _)).continuousAt.tendsto.comp gP
 simp only [lw] at hl₀
 have hl : Tendsto (fun β => aK n (F β) w)
     (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (aK n p w)) := by
   apply hl₀.congr'
   filter_upwards [self_mem_nhdsWithin] with β hβ
   simp only [Function.comp_apply,
     monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1]
 have hr : Tendsto
     (fun β => ((F 0).derivative.roots.map (fun ζ => mobius β ((F 0).eval ζ) - w)).prod)
     (𝓝[ball (0 : ℂ) 1] ξ)
     (𝓝 (((F 0).derivative.roots.map (fun ζ => mobius ξ ((F 0).eval ζ) - w)).prod)) := by
   apply tendsto_multiset_prod
   intro ζ hζ
   exact ((bn (eb ζ ((mem_roots hne).mp hζ))).continuousAt.sub
     continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
 apply tendsto_nhds_unique (hl.congr' ?_) hr
 filter_upwards [self_mem_nhdsWithin] with β hβ
 exact cv n hn F (ball (0 : ℂ) 1) isOpen_ball
   (convex_ball (0 : ℂ) 1).isPreconnected h0
   (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 aQ
   (fun t ht ζ hζ => mobius_denominator_ne_zero (by simpa using ht)
     (hcv ζ ((mem_roots hne).mp hζ))) w β hβ
end EHP
end
section
noncomputable section
open Polynomial
namespace EHP
def ap (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
 C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)
theorem bk (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
   (ap p a b).natDegree = p.natDegree := by
 simp [ap, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
   natDegree_comp, natDegree_C_mul_X a ha]
theorem du (p : ℂ[X]) (hp : p.Monic)
   (a b : ℂ) (ha : a ≠ 0) : (ap p a b).Monic := by
 have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
   rw [add_comm, leadingCoeff_add_of_degree_lt
     (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
 apply monic_C_mul_of_mul_leadingCoeff_eq_one
 rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
   one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]
theorem dE (p : ℂ[X]) (a b z : ℂ) :
   (ap p a b).eval z =
     (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
 simp [ap, eval_comp]
theorem ca (p : ℂ[X]) (a b z : ℂ) :
   (ap p a b).derivative.eval z =
     (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
 simp [ap, derivative_comp, eval_comp]
 ring
theorem cS (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
   IsCriticalPoint (ap p a b) z ↔
     IsCriticalPoint p (a * z + b) := by
 simp only [IsCriticalPoint, ca, mul_eq_zero,
   inv_eq_zero, pow_ne_zero _ ha, ha, false_or]
end EHP
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem bm (β u : ℂ) (hβ : ‖β‖ < 1) :
   u ∈ mobius β '' sphere (0 : ℂ) 1 ↔
     ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ = 1 := by
 have hs : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
   ext w; simp only [mem_sphere, dist_zero_right, mem_ofPred_eq]
 rw [hs, iV β hβ]
 change (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 ↔ _
 have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
 have he : ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ ^ 2 - 1 =
     (1 - ‖β‖ ^ 2) * ((1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re - 1) := by
   change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - conj β‖ ^ 2 - 1 = _
   simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
     Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
     Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, zero_add]
   ring
 rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
 constructor
 · intro h
   rw [h, sub_self, mul_zero] at he
   linarith
 · intro h
   rw [h, sub_self] at he
   have H := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt ht)
   linarith
def circleNormalizedPolynomial (p : ℂ[X]) (β : ℂ) (a : ℝ) : ℂ[X] :=
 ap p (a : ℂ)⁻¹ 0 - C (star β)
theorem circleNormalizedPolynomial_eval (p : ℂ[X]) (β z : ℂ) (a : ℝ) :
   (circleNormalizedPolynomial p β a).eval z =
     (a : ℂ) ^ p.natDegree * p.eval ((a : ℂ)⁻¹ * z) - star β := by
 simp only [circleNormalizedPolynomial, eval_sub, Polynomial.eval_C, dE,
   inv_pow, inv_inv, add_zero]
theorem circleNormalizedPolynomial_natDegree (p : ℂ[X]) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   (circleNormalizedPolynomial p β a).natDegree = p.natDegree := by
 rw [circleNormalizedPolynomial, natDegree_sub_C,
   bk p _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))]
theorem circleNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   (circleNormalizedPolynomial p β a).Monic := by
 have eC := bk p (a : ℂ)⁻¹ 0
   (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
 change (ap p (a : ℂ)⁻¹ 0 - C (star β)).leadingCoeff = 1
 rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
   (natDegree_pos_iff_degree_pos.mp (by simpa only [eC] using hn)))]
 exact du p hp _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
theorem cz (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
   (a : ℝ) (ha : 0 < a) (fJ : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
   lemniscate (circleNormalizedPolynomial p β a) =
     (fun z : ℂ => (a : ℂ) * z) '' (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
 have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
 have mQ : (a : ℂ) ^ p.natDegree = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
   exact_mod_cast fJ
 ext z
 simp only [mem_lemniscate, circleNormalizedPolynomial_eval, mQ]
 constructor
 · intro hz
   refine ⟨(a : ℂ)⁻¹ * z, ?_, ?_⟩
   · exact (bm β _ hβ).mpr hz
   · simp only [← mul_assoc, mul_inv_cancel₀ hac, one_mul]
 · rintro ⟨w, hw, rfl⟩
   simpa only [← mul_assoc, inv_mul_cancel₀ hac, one_mul] using
     (bm β (p.eval w) hβ).mp hw
theorem circleNormalizedPolynomial_length (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
   (a : ℝ) (ha : 0 < a) (fJ : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
   length (circleNormalizedPolynomial p β a) =
     ENNReal.ofReal a * μH[1] (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
 rw [length, cz p β hβ a ha fJ]
 have he : (fun z : ℂ => (a : ℂ) * z) ''
     (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
     (a : ℂ) • (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
   rfl
 rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (Complex.ofReal_ne_zero.mpr ha.ne')]
 simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
 congr 1
 apply NNReal.eq
 simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
   Real.coe_toNNReal a ha.le]
theorem circleNormalizedPolynomial_critical (p : ℂ[X]) (β ζ : ℂ) (a : ℝ) (ha : a ≠ 0) :
   IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
     IsCriticalPoint p ((a : ℂ)⁻¹ * ζ) := by
 have he : IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
     IsCriticalPoint (ap p (a : ℂ)⁻¹ 0) ζ := by
   simp only [circleNormalizedPolynomial, IsCriticalPoint, derivative_sub,
     derivative_C, sub_zero]
 rw [he, cS p _ _ _
   (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha)), add_zero]
def aO (n : ℕ) (β : ℂ) : ℝ :=
 (1 - ‖β‖ ^ 2) ^ ((n : ℝ)⁻¹)
theorem dY (n : ℕ) (hn : 0 < n) (β : ℂ) (hβ : ‖β‖ < 1) :
   0 < aO n β /\
     aO n β ^ n = 1 - ‖β‖ ^ 2 := by
 have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
 exact ⟨Real.rpow_pos_of_pos ht _, Real.rpow_inv_natCast_pow ht.le hn.ne'⟩
end EHP
end
open Polynomial Complex Metric Set MeasureTheory Filter Erdos114
open scoped Topology ENNReal NNReal ComplexConjugate
theorem cn : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
 classical
 intro n hn q hq hd hcv
 have hn2 : 2 ≤ n := by omega
 let c : ℂ := -q.nextCoeff / q.natDegree
 let p := q.comp (X + C c)
 have hp : p.Monic := EHP.monic_comp_translate q hq c
 have hpd : p.natDegree = n := (EHP.natDegree_comp_translate q c).trans hd
 have hpc : EHP.IsCentered p := by
   unfold EHP.IsCentered
   rw [← nextCoeff_of_natDegree_pos (by omega)]
   dsimp only [p]
   rw [EHP.nextCoeff_comp_translate q hq c]
   dsimp only [c]
   field_simp [show (q.natDegree : ℂ) ≠ 0 by exact_mod_cast (show q.natDegree ≠ 0 by omega)]
   <;> ring
 have iz (z : ℂ) : p.eval z = q.eval (z + c) := by simp [p, eval_comp]
 have gf (z : ℂ) : p.derivative.IsRoot z ↔ q.derivative.IsRoot (z + c) := by
   simp [p, derivative_comp, IsRoot, eval_comp]
 have nX (z : ℂ) (hz : EHP.IsCriticalPoint p z) : ‖p.eval z‖ = 1 := by
   rw [iz]
   exact hcv _ ((gf z).mp hz)
 obtain ⟨G,hG0,hG,aQ⟩ := EHP.exists_global_mobius_polynomial_flow n hn2 p hp hpd hpc
   (fun z hz => (nX z hz).le)
 have na (z : ℂ) (hz : EHP.IsCriticalPoint (G 0) z) : ‖(G 0).eval z‖ = 1 := by
   rw [hG0] at hz ⊢
   exact nX z hz
 let ξ : ℝ -> ℂ := fun t => cexp ((t : ℂ) * I)
 have hξ (t : ℝ) : ‖ξ t‖ = 1 := by simp [ξ, Complex.norm_exp, Complex.mul_re]
 have ch : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
 have nM (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) (z : ℂ)
     (hz : z ∈ (G 0).derivative.roots) : 1 - β * (G 0).eval z ≠ 0 :=
   EHP.mobius_denominator_ne_zero (by simpa using hb) (na z ((mem_roots
     (derivative_ne_zero.mpr (by rw [(hG 0 ch).2.1]; omega))).mp hz)).le
 have eb (t : ℝ) (ht : ∀ z, q.derivative.IsRoot z -> ξ t * q.eval z ≠ 1) :
     ∀ z, EHP.IsCriticalPoint (G 0) z -> 1 - ξ t * (G 0).eval z ≠ 0 := by
   intro z hz
   rw [hG0] at hz ⊢
   rw [iz]
   exact sub_ne_zero.mpr (Ne.symm (ht _ ((gf z).mp hz)))
 have hex (t : ℝ) : ∃ f : ℂ[X],
     (∀ z, q.derivative.IsRoot z -> ξ t * q.eval z ≠ 1) ->
     f.Monic /\ f.natDegree = n /\
     Tendsto (fun β => Polynomial.toFn n (G β)) (𝓝[ball (0 : ℂ) 1] (ξ t))
       (𝓝 (Polynomial.toFn n f)) := by
   by_cases ht : ∀ z, q.derivative.IsRoot z -> ξ t * q.eval z ≠ 1
   · obtain ⟨f,hf,hfd,_,hl⟩ := EHP.exists_mobius_boundary_polynomial n hn2 G hG aQ
       (fun z hz => (na z hz).le) (ξ t) (hξ t) (eb t ht)
     exact ⟨f,fun _ => ⟨hf,hfd,hl⟩⟩
   · exact ⟨0,fun H => (ht H).elim⟩
 choose F hF using hex
 let β : ℝ -> ℝ -> ℂ := fun r t => (r : ℂ) * ξ t
 let a : ℝ -> ℝ := fun r => (1-r^2) ^ (1 / (n : ℝ))
 let P : ℝ -> ℝ -> ℂ[X] := fun r t =>
   EHP.circleNormalizedPolynomial (G (β r t)) (β r t) (a r)
 have hβnorm (r t : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ‖β r t‖ = r := by
   simp [β, hξ t, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
 have hβ (r t : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : β r t ∈ ball (0 : ℂ) 1 := by
   simpa [mem_ball, dist_zero_right, hβnorm r t hr] using hr.2
 have ha (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < a r :=
   Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
 have lL (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : a r ^ n = 1 - r ^ 2 := by
   dsimp only [a]
   rw [one_div]
   exact Real.rpow_inv_natCast_pow (by nlinarith [hr.1, hr.2]) (by omega)
 have nt (r t : ℝ) : star (β r t) = (r : ℂ) * cexp (-(t : ℂ) * I) := by
   simp only [β, ξ, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
     map_mul, Complex.conj_I, mul_neg, neg_mul]
   ring
 refine ⟨c,G,F,P,hG0,fun b hb => ⟨(hG b hb).1,(hG b hb).2.1,by
   simpa only [EHP.IsCentered,(hG b hb).2.1] using (hG b hb).2.2⟩,aQ,?_,?_,?_⟩
 · intro t ht
   obtain ⟨hf,hfd,hl⟩ := hF t ht
   refine ⟨hf,hfd,?_,?_⟩
   · intro z hz
     let w := z-c
     have hw : EHP.IsCriticalPoint (G 0) w := by
       rw [hG0]
       apply (gf w).mpr
       simpa [w] using hz
     have he : (G 0).eval w = q.eval z := by
       rw [hG0,iz]; simp [w]
     have H := EHP.boundary_critical_resultant n hn2 G hG aQ (fun z hz => (na z hz).le)
       (ξ t) (hξ t) (eb t ht) (F t) hf hfd hl (EHP.mobius (ξ t) ((G 0).eval w))
     have ll : w ∈ (G 0).derivative.roots :=
       (mem_roots (derivative_ne_zero.mpr (by rw [(hG 0 ch).2.1]; omega))).mpr hw
     have mP : ((G 0).derivative.roots.map (fun z =>
         EHP.mobius (ξ t) ((G 0).eval z) - EHP.mobius (ξ t) ((G 0).eval w))).prod = 0 :=
       Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨w,ll,sub_self _⟩)
     rw [mP,EHP.criticalResultant_eq_product n (by omega) (F t) hf hfd] at H
     obtain ⟨y,hy,mi⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H)
     exact ⟨y,(mem_roots (derivative_ne_zero.mpr (by omega))).mp hy,by
       simpa [EHP.mobius,he,ξ] using sub_eq_zero.mp mi⟩
   · intro k
     have gP : Tendsto (fun b => (G b).coeff k) (𝓝[ball (0 : ℂ) 1] (ξ t))
         (𝓝 ((F t).coeff k)) := by
       have H := ((EHP.continuous_monicFromCoefficients_coeff n k).tendsto
         (Polynomial.toFn n (F t))).comp hl
       rw [EHP.monicFromCoefficients_toFn_of_degree (F t) n hf hfd] at H
       apply H.congr'
       filter_upwards [self_mem_nhdsWithin] with b hb
       simp only [Function.comp_apply, EHP.monicFromCoefficients_toFn_of_degree (G b) n
         (hG b hb).1 (hG b hb).2.1]
     have hbT : Tendsto (fun r => β r t) (𝓝[Iio (1 : ℝ)] 1)
         (𝓝[ball (0 : ℂ) 1] (ξ t)) := by
       apply tendsto_nhdsWithin_iff.mpr
       refine ⟨?_,?_⟩
       · have hc : Continuous (fun r : ℝ => (r : ℂ) * ξ t) := Complex.continuous_ofReal.mul continuous_const
         simpa only [β, Complex.ofReal_one, one_mul] using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
       · filter_upwards [self_mem_nhdsWithin,
           (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hr0
         exact hβ r t ⟨hr0,hr⟩
     apply (gP.comp hbT).congr'
     filter_upwards [self_mem_nhdsWithin,
       (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hr0
     have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hr0,hr⟩
     have hac : (a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha r hr').ne'
     have no : (a r : ℂ)^n = (1 - r^2 : ℂ) := by exact_mod_cast lL r hr'
     have lx : C ((1-r^2 : ℂ)⁻¹) *
         ((P r t).comp (C (a r : ℂ) * X) + C (r * cexp (-(t : ℂ) * I))) = G (β r t) := by
       apply Polynomial.funext
       intro z
       simp only [eval_mul,Polynomial.eval_C,eval_add,eval_comp,Polynomial.eval_X,P,EHP.circleNormalizedPolynomial_eval]
       rw [(hG _ (hβ r t hr')).2.1,no,nt r t,←mul_assoc,inv_mul_cancel₀ hac,one_mul,sub_add_cancel]
       rw [←mul_assoc,inv_mul_cancel₀ (by rw [←no]; exact pow_ne_zero _ hac),one_mul]
     simpa only [Function.comp_apply,a,lx]
 · intro r hr t
   have hb := hβ r t hr
   have hab := (ha r hr).ne'
   refine ⟨EHP.circleNormalizedPolynomial_monic (G (β r t)) (hG _ hb).1 (by rw [(hG _ hb).2.1]; omega) _ _ hab,
     (EHP.circleNormalizedPolynomial_natDegree _ _ _ hab).trans (hG _ hb).2.1,?_⟩
   intro y hy
   have hy' := (EHP.circleNormalizedPolynomial_critical (G (β r t)) (β r t) y _ hab).mp hy
   obtain ⟨z,hz,he⟩ := EHP.critical_value_of_mobius_flow n hn2 G (ball (0 : ℂ) 1)
     isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected ch
     (fun b hb => ⟨(hG b hb).1,(hG b hb).2.1⟩) (hG 0 ch).2.2 aQ nM _ hb _ hy'
   have hz' : q.derivative.IsRoot (z+c) := (gf z).mp (by simpa only [hG0, EHP.IsCriticalPoint, IsRoot] using hz)
   have he' : (G 0).eval z = q.eval (z+c) := by rw [hG0,iz]
   refine ⟨z+c,hz',?_⟩
   change (EHP.circleNormalizedPolynomial (G (β r t)) (β r t) (a r)).eval y = _
   rw [EHP.circleNormalizedPolynomial_eval,(hG _ hb).2.1,he,he',nt]
   have no : (a r : ℂ)^n = (1 - r^2 : ℂ) := by exact_mod_cast lL r hr
   rw [no]
   have nL : 1 - β r t * q.eval (z+c) ≠ 0 :=
     EHP.mobius_denominator_ne_zero (by simpa using hb) (hcv _ hz').le
   have nI : ξ t * cexp (-(t : ℂ)*I) = 1 := by
     dsimp only [ξ]
     rw [←Complex.exp_add]
     simp
   dsimp only [EHP.mobius]
   simp only [β,ξ] at nL ⊢
   have nI' : cexp ((t : ℂ)*I) * cexp (-(t : ℂ)*I) = 1 := nI
   apply (eq_div_iff nL).mpr
   rw [sub_mul, mul_assoc, div_mul_cancel₀ _ nL]
   linear_combination (r : ℂ)^2 * q.eval (z+c) * (nI'-1)
 · intro r hr t
   dsimp only
   have hb := hβ r t hr
   have H := EHP.circleNormalizedPolynomial_length (G (β r t)) (β r t)
     (by simpa using hb) (a r) (ha r hr)
     (by rw [(hG _ hb).2.1,lL r hr,hβnorm r t hr])
   change (1-r^2)^(-(1/(n:ℝ))) * (EHP.length (P r t)).toReal = _
   rw [show EHP.length (P r t) = _ from H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (ha r hr).le]
   rw [←mul_assoc,Real.rpow_neg (by nlinarith [hr.1,hr.2] : 0 ≤ 1-r^2)]
   change (a r)⁻¹ * a r * _ = _
   rw [inv_mul_cancel₀ (ha r hr).ne',one_mul]
   rfl
end
end
end
end
end
end
end
end OMACombCase1
namespace OMACombCase2
noncomputable section
section CircleIntegralBackport
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E : Type*} [RCLike 𝕜]
 [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
 {c : ℂ} {R : ℝ} {bound : ℂ -> ℝ}
theorem dx {f : ℂ -> E}
   (hf : AEStronglyMeasurable (f <| circleMap c R ·) (volume.restrict (Ι 0 (2 * π)))) :
   AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
     (volume.restrict (Ι 0 (2 * π))) := by
 have : Continuous (deriv (circleMap c R) ·) := by simp only [deriv_circleMap]; fun_prop
 exact this.aestronglyMeasurable.smul hf
theorem js {v : E} {θ b : ℝ} (h : ‖v‖ ≤ b) :
   ‖deriv (circleMap c R) θ • v‖ ≤ |R| * b := by
 grw [norm_smul_le, h]; simp
theorem ef
   {F : 𝕜 -> ℂ -> E} {F' : 𝕜 -> ℂ -> E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ 𝓝 x₀)
   (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap c R θ))
     (volume.restrict (Ι 0 (2 * π))))
   (hF_int : CircleIntegrable (F x₀) c R)
   (hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' x₀ (circleMap c R θ))
     (volume.restrict (Ι 0 (2 * π))))
   (h_bound : ∀ z ∈ sphere c |R|, ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
   (bound_integrable : CircleIntegrable bound c R)
   (h_diff : ∀ z ∈ sphere c |R|, ∀ x ∈ s, HasDerivAt (fun x ↦ F x z) (F' x z) x) :
   CircleIntegrable (F' x₀) c R /\
     HasDerivAt (fun x ↦ ∮ z in C(c, R), F x z) (∮ z in C(c, R), F' x₀ z) x₀ := by
 rw [circleIntegrable_iff]
 exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (bound := fun θ ↦ |R| * bound (circleMap c R θ)) hs
   (hF_meas.mono fun _ hx ↦ dx hx)
   ((circleIntegrable_iff R).mp hF_int) (dx hF'_meas)
   (.of_forall fun θ _ x hx ↦
     js (h_bound _ (circleMap_mem_sphere' c R θ) x hx))
   (bound_integrable.const_mul _)
   (.of_forall fun θ _ x hx ↦ (h_diff _ (circleMap_mem_sphere' c R θ) x hx).const_smul _)
end CircleIntegralBackport
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi)
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
   z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
end EHP
end
section
open Polynomial
open MeasureTheory
namespace EHP
export OMACombCase1.EHP (kx bi)
def dl (p : ℂ[X]) : ℝ[X] :=
 Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
   (dl p).coeff j = (p.coeff j).im := rfl
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
theorem fz (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ -> p.eval ζ = v) :
   ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
 have hq : (p - C v).Monic := by
   exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
 have hnq : 0 < (p - C v).natDegree := by simpa using hn
 have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ -> (p - C v).IsRoot ζ := by
   intro ζ hζ
   have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
   simp [IsRoot.def, hv ζ hpc]
 obtain ⟨z₀, hz₀⟩ := cQ (p - C v) hq hnq hc
 refine ⟨z₀, ?_⟩
 simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem bE (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
   p - C w ≠ 0 := by
 apply ne_zero_of_natDegree_gt (n := 0)
 simpa only [natDegree_sub_C] using hn
end EHP
end
section
open Polynomial
open scoped MeasureTheory
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem kI (p : ℂ[X]) (u a : ℂ) :
   lemniscate (p.comp (C u * X + C a)) =
     (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
 ext z
 simp [lemniscate, Polynomial.eval_comp]
theorem jT (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
   length (p.comp (C u * X + C a)) = length p := by
 have hu₀ : u ≠ 0 := by
   intro h
   simp [h] at hu
 have hi : Isometry (fun z : ℂ => u * z + a) := by
   apply isometry_iff_dist_eq.mpr
   intro z w
   simp only [dist_eq_norm]
   calc
     ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
     _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
 have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
   intro w
   refine ⟨(w - a) / u, ?_⟩
   field_simp
   ring
 unfold length
 rw [kI, hi.hausdorffMeasure_preimage (Or.inr hs)]
 simp [hs.range_eq]
theorem ld (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
   lemniscate (C v * p) = lemniscate p := by
 ext z
 simp [lemniscate, hv]
theorem ly (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
   length (C v * p) = length p := by
 unfold length
 rw [ld p hv]
theorem gd (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
   (hv : ‖v‖ = 1) :
   length (bi n z₀ v) = length (kx n) := by
 obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
 have hun : ‖u‖ ^ n = 1 := by
   rw [← norm_pow, hu, hv]
 have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
 have lx : (bi n z₀ v).comp (C u * X + C z₀) =
     C v * kx n := by
   simp only [bi, sub_comp, pow_comp, X_comp, C_comp,
     add_sub_cancel_right, mul_pow, ← map_pow, hu, kx]
   ring
 calc
   length (bi n z₀ v) =
       length ((bi n z₀ v).comp (C u * X + C z₀)) :=
     (jT _ hu₁ _).symm
   _ = length (C v * kx n) := by rw [lx]
   _ = length (kx n) := ly _ hv
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem cH (p : ℂ[X]) :
   lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
 ext z
 simp [lemniscate]
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
   IsCompact (lemniscate p) := by
 rw [cH]
 exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
   (isCompact_sphere 0 1)
theorem dJ :
   μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
 have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
   (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
 have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
   funext θ
   simp [circleMap]
 rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
 simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem cV
   (f : ℂ -> ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
   (S : Set ℂ) (hS : μH[1] S < ⊤) :
   (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
 let g := hf.localInverse f d a hd
 have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
 obtain ⟨K, V, hV, ks⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
 refine ⟨g '' (V ∩ S), ?_, ?_⟩
 · rw [mem_nhdsWithin_iff_eventually]
   filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
     with z hz hzV
   intro hzS
   exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
 · have lI := (ks.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
     (d := 1) (by norm_num)
   apply lI.trans_lt
   rw [ENNReal.rpow_one]
   exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)
end EHP
end
section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem jf (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
   ∃ (m : ℕ) (φ : ℂ -> ℂ) (b : ℂ),
     0 < m /\ b ≠ 0 /\ φ ζ = 0 /\ HasStrictDerivAt φ b ζ /\
     ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
 classical
 let q : ℂ[X] := p - C (p.eval ζ)
 have hq : q ≠ 0 := by
   intro hq
   have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
   have eC := congrArg Polynomial.natDegree hp
   rw [natDegree_C] at eC
   omega
 let m : ℕ := q.rootMultiplicity ζ
 have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
 obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
 have hgv : g.eval ζ ≠ 0 := by
   intro hz
   exact hgn (dvd_iff_isRoot.mpr hz)
 obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
 have oz : b ≠ 0 := by
   intro h
   simp [h, hm.ne'] at hb
   exact hgv hb.symm
 let φ : ℂ -> ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
 have iw := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
   (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
 have nj : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
   simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
 have hd : HasStrictDerivAt φ b ζ := by
   convert (nj.mul_const b).mul iw using 1
   all_goals try with_reducible_and_instances rfl
   all_goals first | rfl | simp [hgv]
 refine ⟨m, φ, b, hm, oz, by simp [φ], hd, ?_⟩
 intro z
 have he := congrArg (fun r : ℂ[X] => r.eval z) hg
 simp only [q, eval_sub, Polynomial.eval_C, eval_mul, eval_pow, Polynomial.eval_X] at he
 have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
   dsimp [φ]
   rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
   field_simp [hgv]
 rw [hp]
 exact sub_eq_iff_eq_add.mp he
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem cO
   (f : ℂ -> ℂ) (S : Set ℂ) (hcompact : IsCompact S)
   (bY : μH[1] S < ⊤)
   (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
   μH[1] (f '' S) < ⊤ := by
 have ix : LocallyLipschitzOn S f := by
   intro z hz
   obtain ⟨d, hd⟩ := hf z hz
   obtain ⟨K, V, hV, ks⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
   exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, ks⟩
 obtain ⟨K, hK⟩ := ix.exists_lipschitzOnWith_of_compact hcompact
 apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
 rw [ENNReal.rpow_one]
 exact ENNReal.mul_lt_top (by simp) bY
theorem kN (s : ℝ) (hs : 0 ≤ s) :
   (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
 rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
 norm_num
def iR (m : ℕ) (σ z : ℂ) : ℂ :=
 -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def fc (m : ℕ) (σ z : ℂ) : ℂ :=
 z * iR m σ z ^ ((m : ℂ)⁻¹)
theorem jp (m : ℕ) (σ : ℂ) (r : ℝ)
   (hr : r ∈ Set.Icc (0 : ℝ) 1) :
   iR m σ r = -(r : ℂ) ^ m / 2 +
     σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
 have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
 have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
 unfold iR
 rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
   ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
   kN _ hs]
theorem km (m : ℕ) (σ : ℂ)
   (hσ : σ = Complex.I \/ σ = -Complex.I) (r : ℝ)
   (hr : r ∈ Set.Icc (0 : ℝ) 1) :
   iR m σ r ∈ Complex.slitPlane := by
 have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
 have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
   Real.sqrt_pos.mpr (by linarith)
 rw [jp m σ r hr, Complex.mem_slitPlane_iff]
 right
 rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'
theorem jR (m : ℕ) (σ : ℂ)
   (hσ : σ = Complex.I \/ σ = -Complex.I) (r : ℝ)
   (hr : r ∈ Set.Icc (0 : ℝ) 1) :
   ∃ d, HasStrictDerivAt (fc m σ) d (r : ℂ) := by
 have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
 have jV : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
   left
   simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
     ← Complex.ofReal_pow, Complex.ofReal_re]
   linarith
 have fJ := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
 have iw := (fJ.div_const (4 : ℂ)).const_sub (1 : ℂ)
 have iw' := iw.cpow_const (c := (2⁻¹ : ℂ)) jV
 have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
   (iw'.const_mul σ)
 have hb' : ∃ d, HasStrictDerivAt (iR m σ) d (r : ℂ) := by
   exact ⟨_, hb⟩
 obtain ⟨d, hd⟩ := hb'
 have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (km m σ hσ r hr)
 exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem ij (m : ℕ) (σ : ℂ)
   (hσ : σ = Complex.I \/ σ = -Complex.I) :
   μH[1] ((fc m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
 apply cO
 · exact isCompact_Icc.image Complex.continuous_ofReal
 · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
   simp [hausdorffMeasure_real, Real.volume_Icc]
 · rintro z ⟨r, hr, rfl⟩
   exact jR m σ hσ r hr
theorem iK (m : ℕ) (hm : 0 < m) (z : ℂ)
   (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
   ∃ σ u : ℂ, (σ = Complex.I \/ σ = -Complex.I) /\ u ^ m = 1 /\
     z = u * fc m σ (‖z‖ : ℂ) := by
 let r : ℝ := ‖z‖
 have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
 have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
 have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
     1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
 have ci := Complex.normSq_eq_norm_sq (z ^ m)
 have fE := Complex.normSq_eq_norm_sq (z ^ m + 1)
 rw [hz] at fE
 simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
   Complex.one_re, Complex.one_im] at fE ci
 rw [norm_pow] at ci
 change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at ci
 have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
 have fJ : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
 have him : (z ^ m).im ^ 2 =
     (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
   rw [mul_pow, hsq, fJ]
   rw [hre] at ci
   nlinarith
 obtain ⟨σ, hσ, kD⟩ : ∃ σ : ℂ, (σ = Complex.I \/ σ = -Complex.I) /\
     z ^ m = (r : ℂ) ^ m * iR m σ r := by
   rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
   · refine ⟨Complex.I, Or.inl rfl, ?_⟩
     rw [jp m Complex.I r hr]
     apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
     ring
   · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
     rw [jp m (-Complex.I) r hr]
     apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
     ring
 have ha : (fc m σ r) ^ m = z ^ m := by
   rw [fc, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
   exact kD.symm
 by_cases hz0 : z = 0
 · refine ⟨σ, 1, hσ, by simp, ?_⟩
   simp [hz0, fc]
 · have oA : fc m σ r ≠ 0 := by
     intro h
     rw [h, zero_pow hm.ne'] at ha
     exact pow_ne_zero _ hz0 ha.symm
   refine ⟨σ, z / fc m σ r, hσ, ?_, ?_⟩
   · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
   · exact (div_mul_cancel₀ z oA).symm
theorem ic (u : ℂ) (S : Set ℂ)
   (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
 have ks : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
   apply LipschitzWith.of_dist_le_mul
   intro x y
   simp [dist_eq_norm, ← mul_sub]
 apply (ks.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
 rw [ENNReal.rpow_one]
 exact ENNReal.mul_lt_top (by simp) hS
theorem iT (m : ℕ) (hm : 0 < m) :
   μH[1] {z : ℂ | ‖z‖ ≤ 1 /\ ‖z ^ m + 1‖ = 1} < ⊤ := by
 let A : Set ℂ := (fc m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
   (fc m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
 have hA : μH[1] A < ⊤ := measure_union_lt_top
   (ij m Complex.I (Or.inl rfl))
   (ij m (-Complex.I) (Or.inr rfl))
 have lm : Set.Finite {u : ℂ | u ^ m = 1} := by
   have lx : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
     apply ne_zero_of_natDegree_gt (n := 0)
     simpa only [← C_1, natDegree_X_pow_sub_C] using hm
   simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot lx
 have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
   measure_biUnion_lt_top lm (fun u _ => ic u A hA)
 apply lt_of_le_of_lt (measure_mono ?_) hU
 rintro z ⟨hzbound, hz⟩
 obtain ⟨σ, u, hσ, hu, heq⟩ := iK m hm z hz hzbound
 refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
 refine ⟨fc m σ (‖z‖ : ℂ), ?_, heq.symm⟩
 have kr : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
   ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
 rcases hσ with rfl | rfl
 · exact Or.inl ⟨_, kr, rfl⟩
 · exact Or.inr ⟨_, kr, rfl⟩
theorem jF (m : ℕ) (hm : 0 < m) :
   length (X ^ m + 1 : ℂ[X]) < ⊤ := by
 have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by
   rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; exact hm),
     natDegree_X_pow]
   exact hm
 apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
 intro z hz
 by_cases hz0 : z = 0
 · subst z
   refine ⟨{z : ℂ | ‖z‖ ≤ 1 /\ ‖z ^ m + 1‖ = 1}, ?_,
     iT m hm⟩
   rw [mem_nhdsWithin_iff_eventually]
   filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
   intro hzcurve
   exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
 · have bb : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
     simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
       (pow_ne_zero (m - 1) hz0)
   have h := cV
     (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
     ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) bb (Metric.sphere 0 1)
     (dJ.trans_lt ENNReal.ofReal_lt_top)
   rwa [← cH] at h
theorem lc (m : ℕ) (hm : 0 < m) : length (kx m) < ⊤ := by
 have h := gd m hm 0 (-1) (by norm_num)
 have heq : length (X ^ m + 1 : ℂ[X]) = length (kx m) := by
   simpa [bi] using h
 rw [← heq]
 exact jF m hm
theorem jt (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
   length (X ^ m + C v : ℂ[X]) < ⊤ := by
 have h := gd m hm 0 (-v) (by simpa using hv)
 have heq : length (X ^ m + C v : ℂ[X]) = length (kx m) := by
   simpa [bi] using h
 rw [heq]
 exact lc m hm
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem iX (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
 apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
 intro ζ hζ
 obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := jf p hn ζ
 have hv : ‖p.eval ζ‖ = 1 := hζ
 have bY := jt m hm (p.eval ζ) hv
 have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
   ext z
   simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
     Polynomial.eval_X, Polynomial.eval_C]
   rw [hnormal z]
 have h := cV φ ζ b hφ hb
   (lemniscate (X ^ m + C (p.eval ζ))) bY
 rwa [heq] at h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem gQ (f : ℂ -> ℂ) (x d : ℂ)
   (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
   ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
 obtain ⟨U, hU, ks⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
   (by simpa using hK)
 refine ⟨U, hU, fun S hS => ?_⟩
 simpa using (ks.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
theorem gR (f : ℂ -> ℂ) (x d : ℂ)
   (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
   (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
   ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
 let g := hf.localInverse f d x hd
 have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
 obtain ⟨V, hV, ks⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
   (by simpa using hK)
 let U := {z | g (f z) = z} ∩ f ⁻¹' V
 have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
   (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
 refine ⟨U, hU, fun S hS => ?_⟩
 have iy : f '' S ⊆ V := by
   rintro w ⟨z, hz, rfl⟩
   exact (hS hz).2
 have mV : g '' (f '' S) = S := by
   ext z
   constructor
   · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
     have nS : g (f y) = y := (hS hy).1
     rw [nS]
     exact hy
   · intro hz
     exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
 have h := (ks.mono iy).hausdorffMeasure_image_le (d := 1) (by norm_num)
 simpa [mV] using h
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
def bh (f : ℂ -> ℂ) (S : Set ℂ) : Measure ℂ :=
 Measure.map (fun z : S => (z : ℂ))
   ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem bD (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (hf : ContinuousOn f S) (bM : Set.InjOn f S)
   (A : Set ℂ) (hA : MeasurableSet A) :
   bh f S A = μH[1] (f '' (A ∩ S)) := by
 let : CompactSpace S := isCompact_iff_compactSpace.mp hS
 have nK : MeasurableEmbedding (fun z : S => f z) :=
   (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp bM)).measurableEmbedding
 unfold bh
 rw [Measure.map_apply measurable_subtype_coe hA, nK.comap_apply]
 congr 1
 ext z
 constructor
 · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
   exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
 · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
   exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem kQ (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (bM : Set.InjOn f S)
   (K : ℝ≥0) (ks : LipschitzOnWith K f S) :
   bh f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
 apply Measure.le_iff.mpr
 intro A hA
 rw [bD f S hS ks.continuousOn bM A hA,
   Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
 simpa using (ks.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
   (d := 1) (by norm_num)
theorem fI (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (bM : Set.InjOn f S)
   (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
   bh f S ≪ (μH[1] : Measure ℂ).restrict S := by
 have ix : LocallyLipschitzOn S f := by
   intro z hz
   obtain ⟨d, hd⟩ := hf z hz
   obtain ⟨K, V, hV, ks⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
   exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, ks⟩
 obtain ⟨K, hK⟩ := ix.exists_lipschitzOnWith_of_compact hS
 exact Measure.absolutelyContinuous_of_le_smul (kQ f S hS bM K hK)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem ff (a : ℝ≥0∞) (b : ℝ≥0)
   (h : ∀ K : ℝ≥0, b < K -> a ≤ K) : a ≤ b := by
 apply le_of_forall_gt_imp_ge_of_dense
 intro c hc
 induction c using ENNReal.recTopCoe with
 | top => exact le_top
 | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
theorem kp (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (bY : μH[1] S < ⊤)
   (hf : ContinuousOn f S) (bM : Set.InjOn f S)
   (x d : ℂ) (bb : HasStrictDerivAt f d x) (hd : d ≠ 0)
   (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
   (L : ℝ≥0∞)
   (gP : Tendsto (fun r : ℝ => bh f S (closedBall x r) /
     ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
   L = (‖d‖₊ : ℝ≥0∞) := by
 let μ := (μH[1] : Measure ℂ).restrict S
 let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr bY.ne
 have lW (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
   exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
 have nx : L ≤ (‖d‖₊ : ℝ≥0∞) := by
   apply ff
   intro K hK
   obtain ⟨U, hU, aC⟩ := gQ f x d bb K hK
   apply le_of_tendsto gP
   filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
     self_mem_nhdsWithin] with r hrU hrpos
   rw [ENNReal.div_le_iff (lW r hrpos) (measure_ne_top μ _)]
   rw [bD f S hS hf bM _ isClosed_closedBall.measurableSet,
     Measure.restrict_apply isClosed_closedBall.measurableSet]
   exact aC _ (Set.inter_subset_left.trans hrU)
 have kX : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
   apply ff
   intro K hK
   have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
   obtain ⟨U, hU, aC⟩ := gR f x d bb hd K hK
   have mT : (K : ℝ≥0∞)⁻¹ ≤ L := by
     apply ge_of_tendsto gP
     filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
       self_mem_nhdsWithin] with r hrU hrpos
     apply (ENNReal.le_div_iff_mul_le (Or.inl (lW r hrpos))
       (Or.inl (measure_ne_top μ _))).mpr
     apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
     rw [bD f S hS hf bM _ isClosed_closedBall.measurableSet,
       Measure.restrict_apply isClosed_closedBall.measurableSet]
     exact aC _ (Set.inter_subset_left.trans hrU)
   simpa using ENNReal.inv_le_inv.mpr mT
 have ci : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
   rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
 rw [ci] at kX
 exact le_antisymm nx (ENNReal.inv_le_inv.mp kX)
theorem cc
   (f df : ℂ -> ℂ) (S : Set ℂ) (hS : IsCompact S) (bY : μH[1] S < ⊤)
   (bM : Set.InjOn f S)
   (bb : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ S, df z ≠ 0) :
   bh f S =
     ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
 let μ := (μH[1] : Measure ℂ).restrict S
 let ν := bh f S
 let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr bY.ne
 have hf : ContinuousOn f S := fun z hz =>
   (bb z hz).hasDerivAt.continuousAt.continuousWithinAt
 have lY : μH[1] (f '' S) < ⊤ :=
   cO f S hS bY
     (fun z hz => ⟨df z, bb z hz⟩)
 let : IsFiniteMeasure ν := ⟨by
   change bh f S Set.univ < ⊤
   rw [bD f S hS hf bM _ MeasurableSet.univ, Set.univ_inter]
   exact lY⟩
 have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
   filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
     ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
   exact kp f S hS bY hf bM z (df z)
     (bb z hzS) (hdf z hzS) hzsupport _ hzlim
 have oC : ν ≪ μ := fI f S hS bM
   (fun z hz => ⟨df z, bb z hz⟩)
 have lI : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
   (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ oC)
 exact lI.symm
theorem dw
   (f df : ℂ -> ℂ) (S : Set ℂ) (hS : IsCompact S) (bY : μH[1] S < ⊤)
   (bM : Set.InjOn f S)
   (bb : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ S, df z ≠ 0) :
   μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
 have hf : ContinuousOn f S := fun z hz =>
   (bb z hz).hasDerivAt.continuousAt.continuousWithinAt
 have kW := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
   (cc f df S hS bY bM bb hdf).symm
 rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at kW
 rw [bD f S hS hf bM _ MeasurableSet.univ, Set.univ_inter] at kW
 exact kW.symm
theorem ky (p : ℂ[X]) (hn : 0 < p.natDegree)
   (f df : ℂ -> ℂ) (bM : Set.InjOn f (lemniscate p))
   (bb : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
   μH[1] (f '' lemniscate p) =
     ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
 dw f df (lemniscate p)
   (isCompact_lemniscate p hn) (iX p hn) bM bb hdf
end EHP
end
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
   (p.comp (X + C a)).Monic := by
 change (p.comp (X + C a)).leadingCoeff = 1
 rw [← taylor_apply, leadingCoeff_taylor]
 exact hp
theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
   (p.comp (X + C a)).natDegree = p.natDegree := by
 rw [← taylor_apply, natDegree_taylor]
theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
   (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
 have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
   simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
 rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
   (monic_comp_translate p hp a), hr,
   (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
 simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
   Multiset.sum_replicate, nsmul_eq_mul]
 rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
 ring
end EHP
end
section
open Polynomial Filter Metric
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
structure AnalyticArc where
 map : ℂ -> ℂ
 left : ℝ
 right : ℝ
 injective : Set.InjOn map (Complex.ofReal '' Set.Icc left right)
 analytic : ∀ z ∈ Complex.ofReal '' Set.Icc left right, AnalyticAt ℂ map z
 derivative_ne_zero : ∀ z ∈ Complex.ofReal '' Set.Icc left right, deriv map z ≠ 0
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
def gw (p : ℂ[X]) : ℝ[X] :=
 Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.re (by simp)⟩
@[simp] theorem realPart_coeff (p : ℂ[X]) (j : ℕ) :
   (gw p).coeff j = (p.coeff j).re := rfl
end EHP
end
section
open Polynomial Complex
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ)
theorem dI (p : ℂ[X]) (hp : p.Monic)
   (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
   (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ -> p.eval ζ = v) :
   p = X ^ p.natDegree + C v := by
 have lG : 0 < p.natDegree := by omega
 have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr lG.ne'
 obtain ⟨z₀, hz₀⟩ := fz p hp lG v hv
 have cK : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
 change p.coeff (p.natDegree - 1) = 0 at hc
 have lt : (p - C v).nextCoeff = 0 := by
   rw [nextCoeff_of_natDegree_pos (by simpa using lG), natDegree_sub_C,
     coeff_sub, coeff_C]
   simp [show p.natDegree - 1 ≠ 0 by omega, hc]
 have hh := congrArg Polynomial.nextCoeff cK
 rw [lt, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
   nsmul_eq_mul] at hh
 have hz : z₀ = 0 := by
   have lN : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
   exact neg_eq_zero.mp ((mul_eq_zero.mp lN).resolve_left hn₀)
 simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP)
def as (p : ℂ[X]) : ℂ[X] :=
 C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem be (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
   (as p).Monic := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 simp [as, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem aZ (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (as p).natDegree = p.natDegree - 1 := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 rw [as, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem bq (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
   (as p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 simp [as, IsCriticalPoint, hnz]
theorem bF (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
   (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
   ∃ z : ℕ -> ℂ, (∀ k, IsCriticalPoint (P k) (z k)) /\ Tendsto z atTop (𝓝 ζ) := by
 have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
 obtain ⟨z, hz, gP⟩ := cx
   (as p) (fun k => as (P k))
   (be p hp hn)
   (fun k => be (P k) (hP k) (hkn k))
   (fun k => by rw [aZ _ (hkn k),
     aZ _ hn, hd k])
   (fun j => by
     simp only [as, coeff_C_mul, coeff_derivative, hd]
     exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
   ((bq p hn ζ).mpr hζ)
 exact ⟨z, fun k => (bq (P k) (hkn k) (z k)).mp (hz k),
   gP⟩
theorem bG (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
   (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (M : ℕ -> ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
   (hM : ∀ k ζ, IsCriticalPoint (P k) ζ -> ‖(P k).eval ζ‖ ≤ M k)
   {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
 obtain ⟨z, hz, gP⟩ := bF
   p P hp hn hP hd hc hζ
 have he := dP P p p.natDegree
   (fun k => (hd k).le) le_rfl hc z ζ gP
 exact le_of_tendsto_of_tendsto he.norm hlimM
   (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem cZ (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 2 ≤ p.natDegree) (bA : IsCentered p)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (M : ℕ -> ℝ) (hlimM : Tendsto M atTop (𝓝 0))
   (hM : ∀ k ζ, IsCriticalPoint (P k) ζ -> ‖(P k).eval ζ‖ ≤ M k) :
   p = X ^ p.natDegree := by
 have gf : ∀ ζ, IsCriticalPoint p ζ -> p.eval ζ = 0 := by
   intro ζ hζ
   exact norm_eq_zero.mp (le_antisymm
     (bG p P hp (by omega) hP hd hc M 0
       hlimM hM hζ) (norm_nonneg _))
 simpa using dI p hp hn bA 0 gf
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct)
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
   Continuous (fun a : Fin n -> ℂ => (aa n a).coeff j) := by
 by_cases hj : j < n
 · have he : (fun a : Fin n -> ℂ => (aa n a).coeff j) =
       fun a => a ⟨j, hj⟩ := by
     funext a
     exact aq n a ⟨j, hj⟩
   rw [he]
   exact continuous_apply _
 · have he : (fun a : Fin n -> ℂ => (aa n a).coeff j) =
       fun _ => if j = n then 1 else 0 := by
     funext a
     exact ay n a j (by omega)
   rw [he]
   exact continuous_const
theorem aG (n : ℕ) (hn : 0 < n) (a : Fin n -> ℂ) :
   IsCentered (aa n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
 rw [IsCentered, af]
 exact congrArg (fun z : ℂ => z = 0)
   (aq n a ⟨n - 1, by omega⟩) |>.to_iff
def em (n : ℕ) (M : ℝ) : Set (Fin n -> ℂ) :=
 {a | IsCentered (aa n a) /\
   ∀ ζ, IsCriticalPoint (aa n a) ζ ->
     ‖(aa n a).eval ζ‖ ≤ M}
theorem di (n : ℕ) (hn : 2 ≤ n) :
   ∃ ε : ℝ, 0 < ε /\ ∀ a : Fin n -> ℂ,
     IsCentered (aa n a) -> ‖a‖ = 1 ->
     ∃ ζ : ℂ, IsCriticalPoint (aa n a) ζ /\
       ε < ‖(aa n a).eval ζ‖ := by
 classical
 by_contra! h
 have hex : ∀ k : ℕ, ∃ a : Fin n -> ℂ,
     IsCentered (aa n a) /\ ‖a‖ = 1 /\
     ∀ ζ, IsCriticalPoint (aa n a) ζ ->
       ‖(aa n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
   intro k
   exact h (1 / ((k : ℝ) + 1)) (by positivity)
 choose a hac han hab using hex
 obtain ⟨v, hv, φ, hφ, gP⟩ := (isCompact_sphere (0 : Fin n -> ℂ) 1).tendsto_subseq
   (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
 have dC : ∀ j, Tendsto
     (fun k => (aa n (a (φ k))).coeff j) atTop
     (𝓝 ((aa n v).coeff j)) :=
   fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp gP
 have bA : IsCentered (aa n v) := by
   change (aa n v).coeff ((aa n v).natDegree - 1) = 0
   rw [af]
   have hz : ∀ k, (aa n (a (φ k))).coeff (n - 1) = 0 := by
     intro k
     simpa [IsCentered, af] using hac (φ k)
   exact tendsto_nhds_unique (dC (n - 1))
     (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
 have heq : aa n v = X ^ n := by
   have lT := cZ
     (aa n v) (fun k => aa n (a (φ k)))
     (az n v) (by simpa only [af])
     bA (fun k => az n (a (φ k)))
     (fun k => by simp only [af]) dC
     (fun k => 1 / ((φ k : ℝ) + 1))
     (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
     (fun k => hab (φ k))
   simpa only [af] using lT
 have mh := (cX n v).mp heq
 simp [mh] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW)
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n -> ℂ) :
   ao n 0 a = 0 := by
 funext j
 simp [ao, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n -> ℂ) :
   ao n 1 a = a := by
 funext j
 simp [ao]
theorem dX (n : ℕ) (a : Fin n -> ℂ) :
   Continuous (fun s : ℝ => ao n s a) := by
 apply continuous_pi
 intro j
 exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem ej (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n -> ℂ)
   (hc : IsCentered (aa n a)) :
   IsCentered (aa n (ao n s a)) := by
 rw [aG n hn] at hc ⊢
 simp [ao, hc]
theorem de (n : ℕ) (s : ℝ) (hs : 0 < s)
   (a : Fin n -> ℂ) (M : ℝ)
   (hM : ∀ ζ, IsCriticalPoint (aa n a) ζ ->
     ‖(aa n a).eval ζ‖ ≤ M) :
   ∀ ζ, IsCriticalPoint (aa n (ao n s a)) ζ ->
     ‖(aa n (ao n s a)).eval ζ‖ ≤ s ^ n * M := by
 intro ζ hζ
 have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
 rw [IsCriticalPoint, cb n s hs.ne',
   derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
 have gf : IsCriticalPoint (aa n a) ((s : ℂ)⁻¹ * ζ) := by
   simpa [IsCriticalPoint, hsc] using hζ
 rw [cb n s hs.ne', eval_mul, Polynomial.eval_C, eval_comp,
   eval_mul, Polynomial.eval_C, Polynomial.eval_X, norm_mul, norm_pow,
   Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
 exact mul_le_mul_of_nonneg_left (hM _ gf) (pow_nonneg hs.le n)
theorem cE (n : ℕ) (a : Fin n -> ℂ) (ha : 1 < ‖a‖) :
   ∃ s : ℝ, 0 < s /\ s ≤ 1 /\ ‖ao n s a‖ = 1 := by
 have eQ := (dX n a).norm
 have hm : (1 : ℝ) ∈ Set.Icc (‖ao n 0 a‖) (‖ao n 1 a‖) := by
   simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
   exact ⟨by norm_num, ha.le⟩
 obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
   eQ.continuousOn hm
 refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
 intro hz
 simp [← hz] at he
theorem bN (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
   ∃ B : ℝ, ∀ a ∈ em n M, ‖a‖ ≤ B := by
 obtain ⟨ε, hε, hgap⟩ := di n hn
 refine ⟨max 1 (M / ε), ?_⟩
 intro a ha
 by_cases ha1 : ‖a‖ ≤ 1
 · exact ha1.trans (le_max_left _ _)
 · obtain ⟨s, hs, hs1, ci⟩ := cE n a (lt_of_not_ge ha1)
   obtain ⟨ζ, hζ, hζgap⟩ := hgap (ao n s a)
     (ej n (by omega) s a ha.1) ci
   have hb := de n s hs a M ha.2 ζ hζ
   have hεM : ε < s ^ n * M := hζgap.trans_le hb
   have lo : (s ^ n)⁻¹ ≤ M / ε := by
     apply (le_div_iff₀ hε).mpr
     apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
     simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
   exact (cW n s hs hs1 a ci).trans
     (lo.trans (le_max_right _ _))
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW)
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def ad (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem fV (p : ℂ[X]) :
   p ^ 2 = p.derivative * deformationQuotient p + ad p := by
 exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem dj (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
   (ad p).natDegree < p.natDegree - 1 := by
 have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
 simpa [ad, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM)
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU)
end EHP
end
section
open MvPolynomial
open scoped BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU)
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU)
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU)
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU)
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU)
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end EHP
end
section
open Metric
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end EHP
end
section
open Metric Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
end EHP
end
section
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd)
end EHP
end
section
open MvPolynomial Metric Set
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd)
end EHP
end
section
open MvPolynomial Metric Set Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd)
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd)
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd)
end EHP
end
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd)
end EHP
end
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd)
theorem fr
   (f g : ℂ -> ℂ -> ℂ) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
   (hf : ∀ β ∈ U, AnalyticOnNhd ℂ (f β) V)
   (hg : ∀ β ∈ U, AnalyticOnNhd ℂ (g β) V)
   (aQ : ∀ β ∈ U, ∀ z ∈ V, HasDerivAt (fun t => f t z) (g β z) β)
   (aC : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ B : ℝ, ∀ t ∈ s, ∀ z ∈ V, ‖g t z‖ ≤ B)
   (β z : ℂ) (hβ : β ∈ U) (hz : z ∈ V) :
   HasDerivAt (fun t => deriv (f t) z) (deriv (g β) z) β := by
 obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hz)
 obtain ⟨s, hs, B, hB⟩ := aC β hβ
 let k : ℂ -> ℂ := fun w => 1 / (w - z) ^ 2
 have hks : ContinuousOn k (sphere z |ρ|) := by
   apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
   intro w hw
   apply pow_ne_zero _
   apply sub_ne_zero.mpr
   intro he
   change w = z at he
   subst w
   have hh : (0 : ℝ) = ρ := by
     simpa only [mem_sphere, dist_self, abs_of_pos hρ] using hw
   linarith
 have hsV : sphere z |ρ| ⊆ V := by
   rw [abs_of_pos hρ]
   exact sphere_subset_closedBall.trans hρV
 have hcf (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * f t w) (sphere z |ρ|) :=
   hks.mul ((hf t ht).continuousOn.mono hsV)
 have hcg (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * g t w) (sphere z |ρ|) :=
   hks.mul ((hg t ht).continuousOn.mono hsV)
 have hI := ef
   (F := fun t w => k w * f t w) (F' := fun t w => k w * g t w)
   (c := z) (R := ρ) (bound := fun _ => (1 / ρ ^ 2) * B)
   (s := s ∩ U) (inter_mem hs (hU.mem_nhds hβ)) (by
     filter_upwards [hU.mem_nhds hβ] with t ht
     exact ((hcf t ht).comp_continuous (continuous_circleMap z ρ)
       (circleMap_mem_sphere' z ρ)).aestronglyMeasurable)
   (hcf β hβ).circleIntegrable'
   (((hcg β hβ).comp_continuous (continuous_circleMap z ρ)
     (circleMap_mem_sphere' z ρ)).aestronglyMeasurable) (by
     intro w hw t ht
     have jW : ‖w - z‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
     simp only [norm_mul, k, norm_div, norm_one, norm_pow, jW]
     exact mul_le_mul_of_nonneg_left (hB t ht.1 w (hsV hw)) (by positivity))
   (circleIntegrable_const _ z ρ) (by
     intro w hw t ht
     exact (aQ t ht.2 w (hsV hw)).const_mul (k w))
 let C : ℂ := 2 * (Real.pi : ℂ) * I
 have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
 have hIf (t : ℂ) (ht : t ∈ U) :
     (∮ w in C(z, ρ), k w * f t w) = C * deriv (f t) z := by
   simpa only [k, C, smul_eq_mul] using
     ((hf t ht).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
 have hIg : (∮ w in C(z, ρ), k w * g β w) = C * deriv (g β) z := by
   simpa only [k, C, smul_eq_mul] using
     ((hg β hβ).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
 have H := hI.2.const_mul C⁻¹
 rw [hIg, ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at H
 apply H.congr_of_eventuallyEq
 filter_upwards [hU.mem_nhds hβ] with t ht
 rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
end EHP
end
section
open Polynomial Metric
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF)
theorem eg (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r ->
       HasDerivAt (fun t => (F t).coeff j) ((ar G (F β)).coeff j) β) := by
 let a₀ : Fin n -> ℂ := Polynomial.toFn n p
 have ha₀ : aa n a₀ = p := by
   subst n
   exact ct p hp
 obtain ⟨r, hr, a, ha0, ha⟩ := bZ (al n G)
   (aJ n (by omega) G) a₀
 have ft (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     HasDerivAt (fun t => a t j) (al n G (a β) j) β := by
   exact (ContinuousLinearMap.proj j : (Fin n -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
 have lV (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
   have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
       HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
     simpa only [dF n hn G] using ft ⟨n - 1, by omega⟩ t ht
   have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
     (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
     (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
   rw [ha0] at H
   have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
     change p.coeff (n - 1) = 0
     simpa only [IsCentered, hd] using hc
   exact H.trans hc0
 refine ⟨r, hr, (fun β => aa n (a β)), ?_, ?_, ?_⟩
 · simpa only [ha0] using ha₀
 · intro β hβ
   exact ⟨az n _, af n _,
     (aG n (by omega) _).mpr (lV β hβ)⟩
 · intro j β hβ
   by_cases hj : j < n
   · simpa only [aq n _ ⟨j, hj⟩, al] using
       ft ⟨j, hj⟩ β hβ
   · have hR : (ar G (aa n (a β))).coeff j = 0 := by
       apply coeff_eq_zero_of_natDegree_lt
       have H := aP G (aa n (a β))
         (by simpa only [af])
       rw [af] at H
       omega
     simp only [ay n _ j (by omega), hR]
     exact hasDerivAt_const β _
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm)
theorem cd (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
   (a : ℂ -> Fin n -> ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
   (h0 : 0 ∈ U) (bA : IsCentered (aa n (a 0)))
   (ha : ∀ β ∈ U, HasDerivAt a (al n G (a β)) β) :
   (∀ β ∈ U, IsCentered (aa n (a β))) /\
   (∀ j β, β ∈ U -> HasDerivAt (fun t => (aa n (a t)).coeff j)
     ((ar G (aa n (a β))).coeff j) β) := by
 have ft (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
     HasDerivAt (fun t => a t j) (al n G (a β) j) β :=
   (ContinuousLinearMap.proj j : (Fin n -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
 constructor
 · intro β hβ
   apply (aG n (by omega) _).mpr
   have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
     simpa only [dF n hn G] using ft ⟨n - 1, by omega⟩ t ht
   have H := hU.is_const_of_deriv_eq_zero hUc
     (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
     (fun t ht => (hd0 t ht).deriv) hβ h0
   exact H.trans ((aG n (by omega) _).mp bA)
 · intro j β hβ
   by_cases hj : j < n
   · simpa only [aq n _ ⟨j, hj⟩, al] using
       ft ⟨j, hj⟩ β hβ
   · have hR : (ar G (aa n (a β))).coeff j = 0 := by
       apply coeff_eq_zero_of_natDegree_lt
       have H := aP G (aa n (a β))
         (by simpa only [af])
       rw [af] at H
       omega
     simp only [ay n _ j (by omega), hR]
     exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Metric
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
   (hp : p.Monic) (hd : p.natDegree = n) :
   aa n (Polynomial.toFn n p) = p := by
 subst n
 exact ct p hp
theorem dK (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
   (F : ℂ -> ℂ[X]) (r : ℝ) (hr : 0 < r)
   (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) r ->
     HasDerivAt (fun t => (F t).coeff j) ((ar G (F β)).coeff j) β)
   (z : ℂ) :
   ∃ ρ > (0 : ℝ), ρ ≤ r /\ ∃ φ : ℂ -> ℂ, φ 0 = z /\
     ∀ β ∈ ball (0 : ℂ) ρ,
       HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     HasDerivAt a (al n G (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, iJ β hβ] using! aQ j β hβ
 obtain ⟨s, hs, γ, hγ0, hγ⟩ := bZ (av n G)
   (bd n (by omega) G) (a 0, z)
 let ρ : ℝ := min r s
 have hρ : 0 < ρ := lt_min hr hs
 have hρr : ρ ≤ r := min_le_left _ _
 have hρs : ρ ≤ s := min_le_right _ _
 have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
   apply aU (al n G) (a 0)
     (aJ n (by omega) G (a 0) (Set.mem_univ _))
     a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
     (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
   · intro β hβ
     exact ha β (ball_subset_ball hρr hβ)
   · intro β hβ
     exact (hγ β (ball_subset_ball hρs hβ)).fst
   · rfl
   · simpa only [hγ0]
 refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
 · simpa only [hγ0]
 · intro β hβ
   have H := (hγ β (ball_subset_ball hρs hβ)).snd
   change HasDerivAt (fun β => (γ β).2)
     ((G.comp (aa n (γ β).1) /
       (aa n (γ β).1).derivative).eval (γ β).2) β at H
   have he : a β = (γ β).1 := heq hβ
   rwa [← he, iJ β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd)
alias bc := OMACombCase1.EHP.bc

theorem db (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (G : ℂ[X])
   (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
   (fs : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ar G (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
   HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
 have hd : (F β).natDegree = n := fs.self_of_nhds
 have hR : (ar G (F β)).natDegree < n + 1 := by
   have H := aP G (F β) (by omega)
   omega
 have H := bc F (ar G (F β)) φ _ β (n + 1)
   (fs.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
 convert H using 1
 have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
   (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
 simpa only [eval_add, eval_mul, eval_comp, ar, add_comm] using he.symm
end EHP
end
section
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf)
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
alias mobius_denominator_ne_zero := OMACombCase1.EHP.mobius_denominator_ne_zero

theorem jS {β w : ℂ} (hw : 1 - β * w ≠ 0) :
   mobius (-β) (mobius β w) = w := by
 have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
   dsimp [mobius]
   field_simp
   ring
 rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem bn {β w : ℂ} (hw : 1 - β * w ≠ 0) :
   HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
 have h := (hasDerivAt_const β w).div
   ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 all_goals first | rfl | (simp only [mobius, Pi.sub_apply, Pi.div_apply, id]; field_simp [hw]; ring)
theorem iV (β : ℂ) (hβ : ‖β‖ < 1) :
   mobius β '' {w : ℂ | ‖w‖ = 1} =
     {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
 ext u
 constructor
 · rintro ⟨w, hw, rfl⟩
   apply (cf β (mobius β w)).mp
   have hd := mobius_denominator_ne_zero hβ hw.le
   have he : mobius β w = w * (1 + β * mobius β w) := by
     have kK : mobius β w * (1 - β * w) = w := by
       exact div_mul_cancel₀ w hd
     linear_combination kK
   calc
     ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
     _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
 · intro h
   have he := (cf β u).mpr h
   have hd : 1 + β * u ≠ 0 := by
     intro hz
     have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
     simp [hu] at hz
   refine ⟨mobius (-β) u, ?_, ?_⟩
   · dsimp [mobius]
     rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
   · simpa using jS (β := -β) (w := u) (by simpa using hd)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw)
theorem cs (f : ℂ -> ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
   (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
   (hf0 : f 0 = w) (eb : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
   Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
 apply aU (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
   f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
   (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
 · intro β hβ
   exact bn (eb β hβ)
 · exact hf0
 · simp [mobius]
theorem eV (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) /\
     ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r /\ ∃ φ : ℂ -> ℂ, φ 0 = z /\
       (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) /\
       (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
 obtain ⟨r, hr, F, hF0, hF, aQ⟩ := eg n hn (X ^ 2) p hp hd hc
 refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
 · simpa only [ar, pow_comp, X_comp, ad] using aQ
 · intro z
   obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := dK n hn (X ^ 2) F r hr
     (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) aQ z
   let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
   have hρ : 0 < ρ := by dsimp [ρ]; positivity
   have hρs : ρ ≤ s := min_le_left _ _
   have hρr : ρ ≤ r := hρs.trans hsr
   have iz (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
       HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
     have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
     have eC : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
       Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
     simpa only [eval_pow, Polynomial.eval_X] using db F φ (X ^ 2) β n hn
       eC (fun j => aQ j β hb) (hφ β (ball_subset_ball hρs hβ))
   refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
   · intro β hβ
     simpa only [pow_comp, X_comp, deformationQuotient] using
       hφ β (ball_subset_ball hρs hβ)
   · apply cs (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ iz
     · simp only [hF0, hφ0]
     · intro β hβ
       apply cw
       have H : ‖β‖ < ρ := by simpa using hβ
       exact H.trans_le (min_le_right _ _)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co)
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev)
theorem fg (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j, 1 ≤ j -> j < m -> (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (ad p)).eval z +
       (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
     (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
       (Polynomial.derivative^[m] p).eval z := by
 have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
   (fV p)
 rw [dg, eval_add,
   ev p z m hm hp,
   dA p.derivative (deformationQuotient p) z m hm] at H
 · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
       Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
   rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
   linear_combination -H
 · intro j hj
   have he : Polynomial.derivative^[j] p.derivative =
       Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
   rw [he]
   exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev)
alias dp := OMACombCase1.EHP.dp

theorem ez (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (fs : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (kX : ∀ j, 1 ≤ j -> j < m ->
     (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
   HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
     ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
       (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
 have hd : (F β).natDegree = n := fs.self_of_nhds
 have hR : (ad (F β)).natDegree < n + 1 := by
   have H := dj (F β) (by omega)
   omega
 have H := dp F (ad (F β)) φ _ β (n + 1) m
   (fs.mono (fun t ht => by omega)) hR hF hφ
 rwa [fg (F β) (φ β) m hm kX] at H
theorem cy (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (M : ℕ) (bR : ∀ j, 1 ≤ j -> j ≤ M ->
     (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
   ∀ m, 1 ≤ m -> m ≤ M -> ∀ β ∈ U,
     (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha : AnalyticOnNhd ℂ a U := by
   apply AnalyticOnNhd.pi
   intro j
   exact (show DifferentiableOn ℂ (fun t => a t j) U from
     fun β hβ => (aQ j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have hφa : AnalyticOnNhd ℂ φ U :=
   (show DifferentiableOn ℂ φ U from
     fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have iz : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
   have H := (bS n (aE n)).comp (ha.prod hφa)
     (Set.mapsTo_univ _ _)
   simp only [aL] at H
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change (aa n (a β)).eval (φ β) = (F β).eval (φ β)
   rw [iJ β hβ]
 have hQ : AnalyticOnNhd ℂ
     (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
   have H := (co n (by omega) (X ^ 2)).comp
     (ha.prod hφa) (Set.mapsTo_univ _ _)
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change ((X ^ 2).comp (aa n (a β)) /
     (aa n (a β)).derivative).derivative.eval (φ β) = _
   simp only [iJ β hβ, pow_comp, X_comp, deformationQuotient]
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
   intro hm hMm
   have hA : AnalyticAt ℂ
       (fun β => 2 * (F β).eval (φ β) -
         (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
     ((analyticOnNhd_const.mul iz).sub (analyticOnNhd_const.mul hQ)) 0 h0
   apply dd _ _ U hU hUc h0 hA _ (bR m hm hMm)
   intro β hβ
   exact ez n hn F φ β m hm
     (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
     (fun j => aQ j β hβ) (hφ β hβ)
     (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev)
theorem bg (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
   ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
     (F β).derivative.rootMultiplicity (φ β) := by
 let M := (F 0).derivative.rootMultiplicity (φ 0)
 have bR (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
     (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
   have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
     (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
   change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
   rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
   exact H
 have H := cy n hn F φ U hU hUc h0 hF aQ hφ M bR
 intro β hβ
 by_cases hM : M = 0
 · change M ≤ _
   simp only [hM, Nat.zero_le]
 · have nB : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
     rw [(hF β hβ).2]
     omega)
   have oj := lt_rootMultiplicity_of_isRoot_iterate_derivative
     (p := (F β).derivative) (t := φ β) (n := M - 1) nB (fun j hj => by
       change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
       rw [← Function.iterate_succ_apply]
       exact H (j + 1) (by omega) (by omega) β hβ)
   change M ≤ _
   omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj)
theorem cP (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) /\
     ∀ᶠ β in 𝓝 (0 : ℂ),
       (F β).derivative.roots.map (F β).eval =
         p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
 classical
 obtain ⟨r, hr, F, hF0, hF, aQ, hsource⟩ := eV n hn p hp hd hc
 choose ρ hρ hρr φ hφ0 hφ cB using hsource
 let S := p.derivative.roots.toFinset
 have eQ (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
 have bM := cj S φ
   (fun z _ => hφ0 z) (fun z _ => eQ z)
 have mz : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
   (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
 refine ⟨r, hr, F, hF0, hF, aQ, ?_⟩
 filter_upwards [bM, mz, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
 have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
     p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
   have H := bg n hn F (φ z)
     (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
     (mem_ball_self (hρ z))
     (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
       (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
     (fun j t ht => aQ j t (ball_subset_ball (hρr z) ht)) (hφ z)
     β (hballsβ z (by simpa [S] using hz))
   simpa only [hF0, hφ0 z] using H
 have lO := ck p.derivative (F β).derivative
   (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
   (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
 rw [← lO, Multiset.map_map]
 apply Multiset.map_congr rfl
 intro z hz
 exact cB z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
   aK n p w =
     (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
 have hn0 : 0 < p.natDegree := by omega
 have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
 have ci : C (n : ℂ)⁻¹ * p.derivative = as p := by
   simp only [as, hd]
 have fs : (p - C w).natDegree ≤ n := by
   simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
 have H := resultant_eq_prod_eval (as p) (p - C w) n fs
   (IsAlgClosed.splits _)
 rw [aZ p hn0, hd,
   (be p hp hn0).leadingCoeff, one_pow, one_mul] at H
 change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
 rw [ci, H]
 simp only [as, hd, roots_C_mul _ (inv_ne_zero hnc),
   eval_sub, Polynomial.eval_C]
theorem bL (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
   aK n p (p.eval z) = 0 := by
 rw [criticalResultant_eq_product n (by omega) p hp hd]
 apply Multiset.prod_eq_zero
 apply Multiset.mem_map.mpr
 exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt)
theorem ea (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
   (F H : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (hH : ∀ β ∈ U, (H β).Monic /\ (H β).natDegree = n)
   (hdF : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ar G (F β)).coeff j) β)
   (hdH : ∀ j β, β ∈ U -> HasDerivAt (fun t => (H t).coeff j)
     ((ar G (H β)).coeff j) β)
   (bR : F 0 = H 0) : Set.EqOn F H U := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 let b : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (H β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have mX (β : ℂ) (hβ : β ∈ U) : aa n (b β) = H β :=
   monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
 have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (al n G (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, iJ β hβ] using! hdF j β hβ
 have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (al n G (b β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, mX β hβ] using! hdH j β hβ
 have hba : b 0 = a 0 := by simp only [a, b, bR]
 have heq := aU (al n G) (a 0)
   (aJ n (by omega) G (a 0) (Set.mem_univ _))
   a b U hU hUc h0 ha hb rfl hba
 intro β hβ
 rw [← iJ β hβ, ← mX β hβ, heq hβ]
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM)
theorem dh (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β) :
   ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
     (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
 obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := cP n hn
   (F 0) (hF 0 h0).1 (hF 0 h0).2 bA
 obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
 let ρ : ℝ := min r ε
 have hρ : 0 < ρ := lt_min hr hε
 have lA : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
 have ma : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
 have heq := ea n (by omega) (X ^ 2) F H
   (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
   (fun β hβ => hF β (ma hβ))
   (fun β hβ => ⟨(hH β (lA hβ)).1, (hH β (lA hβ)).2.1⟩)
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad]
       using (aQ j β (ma hβ)))
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad]
       using (hdH j β (lA hβ))) hH0.symm
 filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
 rw [heq hβ]
 exact hcvβ
theorem cv (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (eb : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
   (w : ℂ) :
   ∀ β ∈ U, aK n (F β) w =
     ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha : AnalyticOnNhd ℂ a U := by
   apply AnalyticOnNhd.pi
   intro j
   exact (show DifferentiableOn ℂ (fun t => a t j) U from
     fun β hβ => (aQ j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have hl : AnalyticOnNhd ℂ (fun β => aK n (F β) w) U := by
   have H := (dt n w).comp ha (Set.mapsTo_univ _ _)
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change aK n (aa n (a β)) w = _
   rw [iJ β hβ]
 have hr : AnalyticOnNhd ℂ
     (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
   apply eM
   intro z hz
   apply AnalyticOnNhd.sub _ analyticOnNhd_const
   exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
     fun β hβ => (bn (eb β hβ z hz)).differentiableAt.differentiableWithinAt
     ).analyticOnNhd hU
 apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
 have hcv := dh n hn F U hU h0 hF bA aQ
 filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
 rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
 have H := congrArg (fun s : Ms ℂ => (s.map (fun v => v - w)).prod) hcvβ
 simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (eb : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
   (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
   ∃ z, IsCriticalPoint (F 0) z /\ (F β).eval ζ = mobius β ((F 0).eval z) := by
 have H := cv n hn F U hU hUc h0 hF bA aQ eb
   ((F β).eval ζ) β hβ
 rw [bL n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
 obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
 refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
 exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem iq (β v : ℂ) (r : ℝ) (hr : r < 1)
   (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
   ‖mobius β v‖ ≤ 1 / (1 - r) := by
 have hd := bV β v r hβ hv
 have hp : 0 < 1 - r := by linarith
 have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
 simp only [mobius, norm_div]
 exact div_le_div₀ zero_le_one hv hp hd
theorem dr (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (bR : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
   ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ -> ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
 have eb (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
     1 - β * (F 0).eval z ≠ 0 := by
   have hcv := bR z ((mem_roots (derivative_ne_zero.mpr
     (by rw [(hF 0 h0).2]; omega))).mp hz)
   have H := bV β ((F 0).eval z) r
     (by simpa using hUr hβ) hcv
   exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
 intro β hβ ζ hζ
 obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
   bA aQ eb β hβ ζ hζ
 rw [he]
 exact iq β ((F 0).eval z) r hr (by simpa using hUr hβ) (bR z hz)
theorem cF (n : ℕ) (hn : 2 ≤ n)
   (r : ℝ) (hr : r < 1) :
   ∃ B : ℝ, ∀ (F : ℂ -> ℂ[X]) (U : Set ℂ),
     IsOpen U -> IsPreconnected U -> 0 ∈ U ->
     (∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) ->
     (∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) ->
     (∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1) ->
     U ⊆ closedBall (0 : ℂ) r -> ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
 obtain ⟨B, hB⟩ := bN n hn (1 / (1 - r))
 refine ⟨B, ?_⟩
 intro F U hU hUc h0 hF aQ bR hUr β hβ
 apply hB
 have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
 change IsCentered (aa n (Polynomial.toFn n (F β))) /\ _
 rw [heq]
 exact ⟨(hF β hβ).2.2, dr n hn F U hU hUc h0
   (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 aQ bR r hr hUr β hβ⟩
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem dq (n : ℕ) (hn : 0 < n) (a : Fin n -> ℂ) (z : ℂ) :
   ‖z‖ ≤ ‖a‖ + ‖(aa n a).eval z‖ + 1 := by
 let p := aa n a
 let w := p.eval z
 let q := p - C w
 have hp : p.Monic := az n a
 have hd : p.natDegree = n := af n a
 have hq : q.Monic := hp.sub_of_left (degree_lt_degree (by simpa only [natDegree_C, hd]))
 have hqd : q.natDegree = n := by simp only [q, natDegree_sub_C, hd]
 have iw : q.IsRoot z := by simp [q, w]
 have hc (j : ℕ) (hj : j ∈ Finset.range q.natDegree) :
     ‖q.coeff j‖₊ ≤ ‖a‖₊ + ‖w‖₊ := by
   have hjn : j < n := by simpa only [Finset.mem_range, hqd] using hj
   have mT : p.coeff j = a ⟨j, hjn⟩ := aq n a ⟨j, hjn⟩
   have H : ‖q.coeff j‖ ≤ ‖a‖ + ‖w‖ := by
     calc
       ‖q.coeff j‖ = ‖a ⟨j, hjn⟩ - (C w).coeff j‖ := by simp only [q, coeff_sub, mT]
       _ ≤ ‖a ⟨j, hjn⟩‖ + ‖(C w).coeff j‖ := norm_sub_le _ _
       _ ≤ ‖a‖ + ‖w‖ := add_le_add (norm_le_pi_norm a ⟨j, hjn⟩) (by
         by_cases hj0 : j = 0
         · simp only [hj0, coeff_C_zero, le_refl]
         · simp only [coeff_C_of_ne_zero hj0, norm_zero, norm_nonneg])
   exact_mod_cast H
 have H : q.cauchyBound ≤ ‖a‖₊ + ‖w‖₊ + 1 := by
   simp only [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
   exact add_le_add (Finset.sup_le hc) le_rfl
 have H' := iw.norm_lt_cauchyBound hq.ne_zero
 exact_mod_cast H'.le.trans H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem fi (n : ℕ) (hn : 2 ≤ n)
   (γ : ℂ -> (Fin n -> ℂ) × ℂ) (r : ℝ) (hr : 0 < r)
   (hγ : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt γ (av n (X ^ 2) (γ β)) β)
   (hc : IsCentered (aa n (γ 0).1)) :
   (∀ β ∈ ball (0 : ℂ) r, IsCentered (aa n (γ β).1)) /\
   (∀ j β, β ∈ ball (0 : ℂ) r ->
     HasDerivAt (fun t => (aa n (γ t).1).coeff j)
       ((ad (aa n (γ β).1)).coeff j) β) /\
   (∀ β ∈ ball (0 : ℂ) r,
     HasDerivAt (fun t => (aa n (γ t).1).eval (γ t).2)
       (((aa n (γ β).1).eval (γ β).2) ^ 2) β) := by
 obtain ⟨hcen, aQ⟩ := cd n hn (X ^ 2) (fun t => (γ t).1)
   (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hc
   (fun β hβ => (hγ β hβ).fst)
 refine ⟨hcen, ?_, ?_⟩
 · simpa only [ar, pow_comp, X_comp, ad] using aQ
 · intro β hβ
   simpa only [eval_pow, Polynomial.eval_X] using
     db (fun t => aa n (γ t).1)
       (fun t => (γ t).2) (X ^ 2) β n hn
       (Eventually.of_forall (fun _ => af n _))
       (fun j => aQ j β hβ) (hγ β hβ).snd
end EHP
end
section
open Polynomial Metric Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem iG (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ ψ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (hψ : ∀ β ∈ U, HasDerivAt ψ ((deformationQuotient (F β)).eval (ψ β)) β)
   (β₀ : ℂ) (hβ₀ : β₀ ∈ U) (heq : φ β₀ = ψ β₀) : EqOn φ ψ U := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (al n (X ^ 2) (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, ar, pow_comp, X_comp,
     iJ β hβ, ad] using! aQ j β hβ
 have hφpair (β : ℂ) (hβ : β ∈ U) :
     HasDerivAt (fun t => (a t, φ t))
       (av n (X ^ 2) (a β, φ β)) β := by
   simpa only [av, pow_comp, X_comp, iJ β hβ, deformationQuotient]
     using! (ha β hβ).prodMk (hφ β hβ)
 have hψpair (β : ℂ) (hβ : β ∈ U) :
     HasDerivAt (fun t => (a t, ψ t))
       (av n (X ^ 2) (a β, ψ β)) β := by
   simpa only [av, pow_comp, X_comp, iJ β hβ, deformationQuotient]
     using! (ha β hβ).prodMk (hψ β hβ)
 have H := bj (av n (X ^ 2))
   (bd n (by omega) (X ^ 2))
   (fun t => (a t, φ t)) (fun t => (a t, ψ t)) U hU hUc β₀ hβ₀ hφpair hψpair
   (by rw [heq])
 intro β hβ
 exact congrArg Prod.snd (H hβ)
end EHP
end
section
open Polynomial Metric Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem bI (β v : ℂ) (r : ℝ) (hβ : ‖β‖ ≤ r) :
   1 - r * ‖v‖ ≤ ‖1 - β * v‖ := by
 have H : ‖β * v‖ ≤ r * ‖v‖ := by
   rw [norm_mul]
   exact mul_le_mul_of_nonneg_right hβ (norm_nonneg v)
 have H' := norm_sub_norm_le (1 : ℂ) (β * v)
 simp only [norm_one] at H'
 linarith
theorem eK (β v : ℂ) (r : ℝ) (hr : r * ‖v‖ < 1)
   (hβ : ‖β‖ ≤ r) : ‖mobius β v‖ ≤ ‖v‖ / (1 - r * ‖v‖) := by
 have hd := bI β v r hβ
 simp only [mobius, norm_div]
 exact div_le_div₀ (norm_nonneg v) le_rfl (by linarith) hd
theorem gS (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖p.eval z‖ < 1) :
   ∃ γ : ℂ -> (Fin n -> ℂ) × ℂ, γ 0 = (Polynomial.toFn n p, z) /\
     ∀ β ∈ ball (0 : ℂ) R, HasDerivAt γ (av n (X ^ 2) (γ β)) β := by
 have mD := monicFromCoefficients_toFn_of_degree p n hp hd
 obtain ⟨B, hB⟩ := cF n hn R hR1
 let C : ℝ := ‖p.eval z‖ / (1 - R * ‖p.eval z‖)
 apply bx (av n (X ^ 2))
   (bd n (by omega) (X ^ 2)) (Polynomial.toFn n p, z)
   R (max B (B + C + 1)) hR
 intro r hr hrR γ hγ0 hγ
 let F : ℂ -> ℂ[X] := fun β => aa n (γ β).1
 have hF0 : F 0 = p := by simp only [F, hγ0, mD]
 have hφ0 : (γ 0).2 = z := by simp only [hγ0]
 obtain ⟨hcen, aQ, iz⟩ := fi n hn γ r hr hγ
   (by simpa only [hγ0, mD])
 have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β) :=
   ⟨az n _, af n _, hcen β hβ⟩
 have mf := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
   (mem_ball_self hr) hF aQ (by simpa only [hF0])
   ((ball_subset_ball hrR).trans ball_subset_closedBall)
 have hid := cs (fun t => (F t).eval (γ t).2) (p.eval z) r hr
   iz (by simp only [hF0, hφ0]) (by
     intro β hβ
     have hb : ‖β‖ ≤ R := (show ‖β‖ < r by simpa using hβ).le.trans hrR
     exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖p.eval z‖)
       (bI β (p.eval z) R hb)))
 intro β hβ
 have haB : ‖(γ β).1‖ ≤ B := by simpa only [F, dm] using mf β hβ
 have hvB : ‖(F β).eval (γ β).2‖ ≤ C := by
   have he : (F β).eval (γ β).2 = mobius β (p.eval z) := hid hβ
   rw [he]
   exact eK β (p.eval z) R hz
     ((show ‖β‖ < r by simpa using hβ).le.trans hrR)
 apply norm_prod_le_iff.mpr
 refine ⟨haB.trans (le_max_left _ _), ?_⟩
 exact (dq n (by omega) (γ β).1 (γ β).2).trans
   ((add_le_add (add_le_add haB hvB) le_rfl).trans (le_max_right _ _))
theorem ip (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
   ∃ φ : ℂ -> ℂ, φ 0 = z /\
     (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) /\
     (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
 have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
 have cK : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
 obtain ⟨γ, hγ0, hγ⟩ := gS n hn (F 0)
   (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2 hcv R hR hR1 z hz
 let H : ℂ -> ℂ[X] := fun β => aa n (γ β).1
 have hH0 : H 0 = F 0 := by
   simp only [H, hγ0]
   exact monicFromCoefficients_toFn_of_degree (F 0) n (hF 0 h0).1 (hF 0 h0).2.1
 obtain ⟨_, hdH, mi⟩ := fi n hn γ R hR hγ
   (by change IsCentered (H 0); rw [hH0]; exact (hF 0 h0).2.2)
 have heq := ea n (by omega) (X ^ 2) F H (ball (0 : ℂ) R)
   isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
   (fun β hβ => ⟨(hF β (cK hβ)).1, (hF β (cK hβ)).2.1⟩)
   (fun _ _ => ⟨az n _, af n _⟩)
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad] using aQ j β (cK hβ))
   (by simpa only [ar, pow_comp, X_comp, ad, H] using hdH) hH0.symm
 have hid := cs (fun t => (H t).eval (γ t).2) ((F 0).eval z) R
   hR mi (by simp only [hH0, hγ0]) (by
     intro β hβ
     exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
       (bI β ((F 0).eval z) R
         (show ‖β‖ < R by simpa using hβ).le)))
 refine ⟨fun β => (γ β).2, by simp only [hγ0], ?_, ?_⟩
 · intro β hβ
   have oE : HasDerivAt (fun t => (γ t).2)
       ((deformationQuotient (H β)).eval (γ β).2) β := by
     simpa only [av, pow_comp, X_comp, deformationQuotient, H]
       using (show HasDerivAt (fun t => (γ t).2)
         (av n (X ^ 2) (γ β)).2 β from (hγ β hβ).snd)
   rwa [← heq hβ] at oE
 · intro β hβ
   rw [heq hβ]
   exact hid hβ
end EHP
end
section
open Metric Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
theorem kg (V : E -> E) (f g : ℂ -> E)
   (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
   (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   ‖f β - g β‖ ≤ ‖f 0 - g 0‖ * Real.exp (‖β‖ * L) := by
 have lE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * β ∈ ball (0 : ℂ) R := by
   simp only [mem_ball, dist_zero_right] at hβ ⊢
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
   exact (mul_le_of_le_one_left (norm_nonneg β) ht.2).trans_lt hβ
 let u : ℝ -> E := fun t => f ((t : ℂ) * β) - g ((t : ℂ) * β)
 have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
     HasDerivAt u (β • (V (f ((t : ℂ) * β)) - V (g ((t : ℂ) * β)))) t := by
   have mN : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
     simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
       using Complex.ofRealCLM.hasDerivAt.mul_const β
   simpa only [Function.comp_def, u] using!
     ((hf _ (lE t ht)).sub (hg _ (lE t ht))).scomp t mN
 have H := norm_le_gronwallBound_of_norm_deriv_right_le
   (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
   (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
   (δ := ‖f 0 - g 0‖) (K := ‖β‖ * L) (ε := 0)
   (by simp [u]) (by
     intro t ht
     rw [norm_smul]
     have H := mul_le_mul_of_nonneg_left (hL _ (lE t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
     simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
 simpa only [u, Complex.ofReal_one, one_mul, sub_zero, mul_one, gronwallBound_ε0] using H
theorem ib (V : E -> E) (f g : ℂ -> E)
   (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
   (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   ‖f 0 - g 0‖ ≤ ‖f β - g β‖ * Real.exp (‖β‖ * L) := by
 have lE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
     (1 - (t : ℂ)) * β ∈ ball (0 : ℂ) R := by
   simp only [mem_ball, dist_zero_right] at hβ ⊢
   rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
     Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
   exact (mul_le_of_le_one_left (norm_nonneg β) (by linarith [ht.1] : 1 - t ≤ 1)).trans_lt hβ
 let u : ℝ -> E := fun t => f ((1 - (t : ℂ)) * β) - g ((1 - (t : ℂ)) * β)
 have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
     HasDerivAt u ((-β) •
       (V (f ((1 - (t : ℂ)) * β)) - V (g ((1 - (t : ℂ)) * β)))) t := by
   have mN : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * β) (-β) t := by
     simpa only [Pi.sub_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
       zero_sub, neg_mul, one_mul]
       using! ((hasDerivAt_const t (1 : ℂ)).sub Complex.ofRealCLM.hasDerivAt).mul_const β
   simpa only [Function.comp_def, u] using!
     ((hf _ (lE t ht)).sub (hg _ (lE t ht))).scomp t mN
 have H := norm_le_gronwallBound_of_norm_deriv_right_le
   (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
   (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
   (δ := ‖f β - g β‖) (K := ‖β‖ * L) (ε := 0)
   (by simp [u]) (by
     intro t ht
     rw [norm_smul, norm_neg]
     have H := mul_le_mul_of_nonneg_left (hL _ (lE t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
     simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
 simpa only [u, Complex.ofReal_one, sub_self, zero_mul, sub_zero, mul_one,
   gronwallBound_ε0] using H
variable [CompleteSpace E] [ProperSpace E]
theorem fB (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (B : ℝ) :
   ∃ L ≥ (0 : ℝ), ∀ x y : E, ‖x‖ ≤ B -> ‖y‖ ≤ B ->
     ‖V x - V y‖ ≤ L * ‖x - y‖ := by
 obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn
   (hV.fderiv.continuousOn.mono (subset_univ _))
 refine ⟨max L₀ 0, le_max_right _ _, ?_⟩
 intro x y hx hy
 exact (convex_closedBall (0 : E) B).norm_image_sub_le_of_norm_fderiv_le
   (fun z _ => (hV z (mem_univ _)).differentiableAt)
   (fun z hz => (hL₀ z hz).trans (le_max_left _ _))
   (by simpa using hy) (by simpa using hx)
end EHP
end
section
open Polynomial Metric Set
open scoped NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem gU (n : ℕ) (F : ℂ -> ℂ[X])
   (φ : ℂ -> ℂ) (β : ℂ) (hF : (F β).Monic) (hd : (F β).natDegree = n)
   (aQ : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
   HasDerivAt (fun t => (Polynomial.toFn n (F t), φ t))
     (av n (X ^ 2) (Polynomial.toFn n (F β), φ β)) β := by
 have iJ := monicFromCoefficients_toFn_of_degree (F β) n hF hd
 have ha : HasDerivAt (fun t => Polynomial.toFn n (F t))
     (al n (X ^ 2) (Polynomial.toFn n (F β))) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, ar, pow_comp, X_comp,
     iJ, ad] using! aQ j
 simpa only [av, pow_comp, X_comp, iJ, deformationQuotient]
   using! ha.prodMk hφ
theorem gc (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   ∃ K : ℝ≥0, LipschitzOnWith K (Φ β) {z | R * ‖(F 0).eval z‖ < 1} /\
     ∀ z w : ℂ, R * ‖(F 0).eval z‖ < 1 -> R * ‖(F 0).eval w‖ < 1 ->
       ‖z - w‖ ≤ K * ‖Φ β z - Φ β w‖ := by
 obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa using hβ)
 have hr : 0 < r := (norm_nonneg β).trans_lt hβr
 have cK : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
 let a : ℂ -> Fin n -> ℂ := fun t => Polynomial.toFn n (F t)
 have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
     ContinuousAt a t := by
   apply continuousAt_pi.mpr
   intro j
   exact (aQ j t ht).continuousAt
 obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
   (fun t ht => (ha t (cK ht)).continuousWithinAt)
 let C : ℝ := 1 / (R - r)
 let D : ℝ := max B (B + C + 1)
 let γ : ℂ -> ℂ -> (Fin n -> ℂ) × ℂ := fun z t => (a t, Φ t z)
 have hγ (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
     (ht : t ∈ ball (0 : ℂ) r) :
     HasDerivAt (γ z) (av n (X ^ 2) (γ z t)) t := by
   have htR := (ball_subset_ball hrR.le) ht
   exact gU n F (fun t => Φ t z) t
     (hF t htR).1 (hF t htR).2 (fun j => aQ j t htR) (hΦ z hz t htR)
 have aC (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
     (ht : t ∈ ball (0 : ℂ) r) : ‖γ z t‖ ≤ D := by
   have htR := (ball_subset_ball hrR.le) ht
   have haB : ‖a t‖ ≤ B := hB t (ball_subset_closedBall ht)
   have hv : r * ‖(F 0).eval z‖ < 1 :=
     (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
   have mi : ‖(F t).eval (Φ t z)‖ ≤ C := by
     rw [cB z hz t htR]
     refine (eK t ((F 0).eval z) r hv
       (show ‖t‖ < r by simpa using ht).le).trans ?_
     dsimp [C]
     apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
     nlinarith
   have lw := monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2
   have hzB : ‖Φ t z‖ ≤ B + C + 1 := by
     have H := dq n (by omega) (a t) (Φ t z)
     change ‖Φ t z‖ ≤ ‖a t‖ + ‖(aa n (a t)).eval (Φ t z)‖ + 1 at H
     rw [show aa n (a t) = F t from lw] at H
     exact H.trans (add_le_add (add_le_add haB mi) le_rfl)
   exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
 obtain ⟨L, hL, ks⟩ := fB
   (av n (X ^ 2))
   (bd n (by omega) (X ^ 2)) D
 have mH (z w t : ℂ) : ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
   simp only [γ, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
 refine ⟨⟨Real.exp (‖β‖ * L), (Real.exp_pos _).le⟩, ?_, ?_⟩
 · apply LipschitzOnWith.of_dist_le_mul
   intro z hz w hw
   have H := kg (av n (X ^ 2))
     (γ z) (γ w) r L (hγ z hz) (hγ w hw)
     (fun t ht => ks _ _ (aC z hz t ht) (aC w hw t ht)) β (by simpa using hβr)
   rw [mH z w β, mH z w 0, hΦ0 z hz, hΦ0 w hw] at H
   simp only [dist_eq_norm]
   change ‖Φ β z - Φ β w‖ ≤ Real.exp (‖β‖ * L) * ‖z - w‖
   simpa only [mul_comm] using H
 · intro z w hz hw
   have H := ib (av n (X ^ 2))
     (γ z) (γ w) r L (hγ z hz) (hγ w hw)
     (fun t ht => ks _ _ (aC z hz t ht) (aC w hw t ht)) β (by simpa using hβr)
   rw [mH z w β, mH z w 0, hΦ0 z hz, hΦ0 w hw] at H
   change ‖z - w‖ ≤ Real.exp (‖β‖ * L) * ‖Φ β z - Φ β w‖
   simpa only [mul_comm] using H
end EHP
end
section
open Polynomial Metric Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem source_family_uniform_state_bound (n : ℕ) (hn : 1 ≤ n)
   (F : ℂ -> ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (dC : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
   ∃ D : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 ->
     ‖(Polynomial.toFn n (F β), Φ β z)‖ ≤ D := by
 have cK : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
 obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
   (dC.mono cK)
 let C : ℝ := 1 / (R - r)
 refine ⟨max B (B + C + 1), ?_⟩
 intro β hβ z hz
 have hβR := cK hβ
 have haB := hB β hβ
 have hv : r * ‖(F 0).eval z‖ < 1 :=
   (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
 have mi : ‖(F β).eval (Φ β z)‖ ≤ C := by
   rw [cB z hz β hβR]
   refine (eK β ((F 0).eval z) r hv
     (by simpa using hβ)).trans ?_
   dsimp [C]
   apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
   nlinarith
 have hzB : ‖Φ β z‖ ≤ B + C + 1 := by
   have H := dq n (by omega) (Polynomial.toFn n (F β)) (Φ β z)
   rw [monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] at H
   exact H.trans (add_le_add (add_le_add haB mi) le_rfl)
 exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
theorem iZ (n : ℕ) (hn : 1 ≤ n)
   (F : ℂ -> ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (dC : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
   ∃ B : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 ->
     ‖(deformationQuotient (F β)).eval (Φ β z)‖ ≤ B := by
 obtain ⟨D, hD⟩ := source_family_uniform_state_bound n hn F R r hrR Φ hF dC cB
 have ha := cU n (by omega) (X ^ 2)
 obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : (Fin n -> ℂ) × ℂ) D).exists_bound_of_continuousOn
   (ha.continuousOn.mono (subset_univ _))
 refine ⟨B, ?_⟩
 intro β hβ z hz
 have hβR := closedBall_subset_ball hrR hβ
 have H := hB (Polynomial.toFn n (F β), Φ β z) (by simpa using hD β hβ z hz)
 simpa only [pow_comp, X_comp, deformationQuotient,
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] using H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem dZ
   (f : ℂ -> ℂ) (U S : Set ℂ) (hU : IsOpen U) (hS : S.Countable)
   (hc : ContinuousOn f U) (hd : ∀ z ∈ U \ S, DifferentiableAt ℂ f z) :
   AnalyticOnNhd ℂ f U := by
 intro z hz
 obtain ⟨r, hr, cK⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
 exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
   (R := ⟨r, hr.le⟩) hS (hc.mono cK)
   (fun w hw => hd w ⟨cK (ball_subset_closedBall hw.1), hw.2⟩) hr).analyticAt
theorem kv (P : ℂ[X]) (hn : 0 < P.natDegree)
   (f g : ℂ -> ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
   (bM : InjOn f U) (hg : AnalyticOnNhd ℂ g U)
   (cB : ∀ z ∈ U, P.eval (f z) = g z) : AnalyticOnNhd ℂ f U := by
 let S : Set ℂ := {z | z ∈ U /\ P.derivative.eval (f z) = 0}
 have gf : {w : ℂ | P.derivative.eval w = 0}.Finite := by
   simpa only [IsRoot] using
     finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : P.derivative ≠ 0)
 have hS : S.Finite := gf.of_injOn (fun z hz => hz.2)
   (bM.mono (fun z hz => hz.1))
 apply dZ f U S hU hS.countable hf
 intro z hz
 have hne : P.derivative.eval (f z) ≠ 0 := fun H => hz.2 ⟨hz.1, H⟩
 have hp := P.hasStrictDerivAt (f z)
 let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) hne
 have lo : DifferentiableAt ℂ inv (g z) := by
   rw [← cB z hz.1]
   exact (hp.to_localInverse hne).hasDerivAt.differentiableAt
 have hce : f =ᶠ[𝓝 z] fun w => inv (g w) := by
   have H := (hf.continuousAt (hU.mem_nhds hz.1)).tendsto.eventually
     (hp.eventually_left_inverse hne)
   filter_upwards [H, hU.mem_nhds hz.1] with w hw hwU
   rw [cB w hwU] at hw
   exact hw.symm
 exact (lo.comp z (hg z hz.1).differentiableAt).congr_of_eventuallyEq hce
end EHP
end
section
open Polynomial Metric Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem exists_univalent_source_flow_on_ball (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
   ∃ Φ : ℂ -> ℂ -> ℂ,
     (∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z) /\
     (∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
       HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) /\
     (∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
       (F β).eval (Φ β z) = mobius β ((F 0).eval z)) /\
     (∀ β ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) /\
     (∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) := by
 classical
 have hex (z : ℂ) : ∃ φ : ℂ -> ℂ, R * ‖(F 0).eval z‖ < 1 ->
     φ 0 = z /\
     (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) /\
     (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
   by_cases hz : R * ‖(F 0).eval z‖ < 1
   · obtain ⟨φ, hφ⟩ := ip n hn F hF aQ hcv R hR hR1 z hz
     exact ⟨φ, fun _ => hφ⟩
   · exact ⟨fun _ => z, fun H => (hz H).elim⟩
 choose φ hφ using hex
 let Φ : ℂ -> ℂ -> ℂ := fun β z => φ z β
 have cK : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
 have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n :=
   fun β hβ => ⟨(hF β (cK hβ)).1, (hF β (cK hβ)).2.1⟩
 have aQ' := fun j β hβ => aQ j β (cK hβ)
 have bM (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
     InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1} := by
   intro z hz w hw heq
   have H := iG n hn F (φ z) (φ w) (ball (0 : ℂ) R)
     isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hF' aQ'
     (hφ z hz).2.1 (hφ w hw).2.1 β hβ heq
   simpa only [(hφ z hz).1, (hφ w hw).1] using H (mem_ball_self hR)
 refine ⟨Φ, fun z hz => (hφ z hz).1, fun z hz => (hφ z hz).2.1,
   fun z hz => (hφ z hz).2.2, ?_, bM⟩
 intro β hβ
 obtain ⟨K, hK, _⟩ := gc n hn F R hR Φ hF' aQ'
   (fun z hz => (hφ z hz).1) (fun z hz => (hφ z hz).2.1)
   (fun z hz => (hφ z hz).2.2) β hβ
 have hU : IsOpen {z : ℂ | R * ‖(F 0).eval z‖ < 1} :=
   isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
 apply kv (F β) (by rw [(hF' β hβ).2]; omega)
   (Φ β) (fun z => mobius β ((F 0).eval z)) _ hU hK.continuousOn (bM β hβ)
   ?_ (fun z hz => (hφ z hz).2.2 β hβ)
 intro z hz
 change R * ‖(F 0).eval z‖ < 1 at hz
 have eb : 1 - β * (F 0).eval z ≠ 0 :=
   norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
     (bI β ((F 0).eval z) R
       (show ‖β‖ < R by simpa using hβ).le))
 exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)).div
   (analyticAt_const.sub (analyticAt_const.mul
     (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)))) eb
end EHP
end
section
open Polynomial Metric Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem gg (p : ℂ[X]) (hn : 0 < p.natDegree) (z v : ℂ)
   (hz : p.eval z = v) :
   (p - C v).rootMultiplicity z = p.derivative.rootMultiplicity z + 1 := by
 have iw : (p - C v).IsRoot z := by simp only [IsRoot, eval_sub, Polynomial.eval_C, hz, sub_self]
 have lW := (rootMultiplicity_pos (bE p hn v)).mpr iw
 have H := derivative_rootMultiplicity_of_root iw
 simp only [derivative_sub, derivative_C, sub_zero] at H
 omega
theorem ke (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (bM : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (v : ℂ) (hv : R * ‖v‖ < 1) :
   (F 0 - C v).roots.map (Φ β) = (F β - C (mobius β v)).roots := by
 have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
 have hdeg₀ : 0 < (F 0).natDegree := by rw [(hF 0 h0).2]; omega
 have hdegβ : 0 < (F β).natDegree := by rw [(hF β hβ).2]; omega
 have iw (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : (F 0).eval z = v := by
   have H := (mem_roots (bE (F 0) hdeg₀ v)).mp hz
   simpa only [IsRoot, eval_sub, Polynomial.eval_C, sub_eq_zero] using H
 have lK (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : R * ‖(F 0).eval z‖ < 1 := by
   rw [iw z hz]
   exact hv
 apply ck
 · rw [natDegree_sub_C, natDegree_sub_C, (hF 0 h0).2, (hF β hβ).2]
 · exact (bM β hβ).mono (fun z hz => lK z hz)
 · intro z hz
   have iz : (F β).eval (Φ β z) = mobius β v := by
     rw [cB z (lK z hz) β hβ, iw z hz]
   rw [gg (F 0) hdeg₀ z v (iw z hz),
     gg (F β) hdegβ (Φ β z) (mobius β v) iz]
   have H := bg n hn F (fun t => Φ t z)
     (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected h0
     hF aQ (hΦ z (lK z hz)) β hβ
   rw [hΦ0 z (lK z hz)] at H
   omega
theorem kq (p q : ℂ[X]) (hp : 0 < p.natDegree)
   (hq : 0 < q.natDegree) (φ : ℂ -> ℂ) (v w : ℂ)
   (lO : (p - C v).roots.map φ = (q - C w).roots) :
   φ '' {z | p.eval z = v} = {z | q.eval z = w} := by
 ext y
 have hp' := bE p hp v
 have hq' := bE q hq w
 constructor
 · rintro ⟨z, hz, rfl⟩
   have ll : z ∈ (p - C v).roots := (mem_roots hp').mpr (by simpa [IsRoot, sub_eq_zero] using hz)
   have lS : φ z ∈ (q - C w).roots := lO ▸ Multiset.mem_map_of_mem φ ll
   simpa only [mem_setOf_eq, IsRoot, eval_sub, Polynomial.eval_C, sub_eq_zero] using (mem_roots hq').mp lS
 · intro hy
   have lS : y ∈ (q - C w).roots := (mem_roots hq').mpr (by simpa [IsRoot, sub_eq_zero] using hy)
   rw [← lO] at lS
   obtain ⟨z, hz, hzy⟩ := Multiset.mem_map.mp lS
   refine ⟨z, ?_, hzy⟩
   simpa only [mem_setOf_eq, IsRoot, eval_sub, Polynomial.eval_C, sub_eq_zero] using (mem_roots hp').mp hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem gb (f : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (K : ℝ) (z d : ℂ) (hz : z ∈ U) (hd : HasDerivAt f d z)
   (kX : ∀ w ∈ U, ‖w - z‖ ≤ K * ‖f w - f z‖) : d ≠ 0 := by
 have H : 1 ≤ K * ‖d‖ := by
   apply ge_of_tendsto (hd.tendsto_slope.norm.const_mul K)
   filter_upwards [show U ∈ 𝓝[≠] z from nhdsWithin_le_nhds (hU.mem_nhds hz),
     self_mem_nhdsWithin] with w hw hwz
   have lW : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
   rw [slope_def_field, norm_div, ← mul_div_assoc]
   apply (le_div_iff₀ lW).mpr
   simpa only [one_mul] using kX w hw
 intro hd0
 simp only [hd0, norm_zero, mul_zero] at H
 linarith
theorem dn (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
   deriv (Φ β) z ≠ 0 := by
 obtain ⟨K, _, mT⟩ := gc n hn F R hR Φ hF aQ hΦ0 hΦ cB β hβ
 apply gb (Φ β) {z | R * ‖(F 0).eval z‖ < 1}
   (isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const)
   K z (deriv (Φ β) z) hz (hanalytic β hβ z hz).differentiableAt.hasDerivAt
 exact fun w hw => mT w z hw hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem ep (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
   HasDerivAt (fun t => deriv (Φ t) z)
     ((deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z) β := by
 let U := ball (0 : ℂ) R
 let V := {z | R * ‖(F 0).eval z‖ < 1}
 let g : ℂ -> ℂ -> ℂ := fun t w => (deformationQuotient (F t)).eval (Φ t w)
 have hU : IsOpen U := isOpen_ball
 have hV : IsOpen V := isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
 have hg (t : ℂ) (ht : t ∈ U) : AnalyticOnNhd ℂ (g t) V := by
   exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (deformationQuotient (F t))).comp
     (han t ht) (mapsTo_univ _ _)
 have dC : ContinuousOn (fun t => Polynomial.toFn n (F t)) U := by
   intro t ht
   apply ContinuousAt.continuousWithinAt
   apply continuousAt_pi.mpr
   intro j
   exact (aQ j t ht).continuousAt
 have hb (t : ℂ) (ht : t ∈ U) :
     ∃ s ∈ 𝓝 t, ∃ B : ℝ, ∀ u ∈ s, ∀ w ∈ V, ‖g u w‖ ≤ B := by
   obtain ⟨r, htr, hrR⟩ := exists_between (show ‖t‖ < R by simpa [U] using ht)
   obtain ⟨B, hB⟩ := iZ n (by omega) F R r hrR Φ hF dC cB
   refine ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds (by simpa using htr), B, ?_⟩
   exact fun u hu w hw => hB u (ball_subset_closedBall hu) w hw
 have H := fr Φ g U V hU hV han hg
   (fun t ht w hw => hΦ w hw t ht) hb β z hβ hz
 have nZ := ((deformationQuotient (F β)).hasDerivAt (Φ β z)).comp z
   (han β hβ z hz).differentiableAt.hasDerivAt
 simpa only [show deriv (g β) z =
   (deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z from nZ.deriv] using H
theorem ja (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
   AnalyticOnNhd ℂ (fun t => deriv (Φ t) z) (ball (0 : ℂ) R) := by
 apply DifferentiableOn.analyticOnNhd _ isOpen_ball
 intro β hβ
 exact (ep n hn F R Φ hF aQ hΦ cB han β z hβ hz
   ).differentiableAt.differentiableWithinAt
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
theorem gL (P : ℂ[X]) (f g : ℂ -> ℂ)
   (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
   (hg : AnalyticOnNhd ℂ g U) (cB : ∀ z ∈ U, P.eval (f z) = g z)
   (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
 apply DifferentiableOn.analyticOnNhd _ hU
 intro z hz
 have hp := P.hasStrictDerivAt (f z)
 let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
 have lo : DifferentiableAt ℂ inv (g z) := by
   rw [← cB z hz]
   exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
 have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
   have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
     (hp.eventually_left_inverse (hregular z hz))
   filter_upwards [H, hU.mem_nhds hz] with w hw hwU
   rw [cB w hwU] at hw
   exact hw.symm
 exact ((lo.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
theorem dU (J : ℂ -> ℂ) (R : ℝ) (hR : 0 < R)
   (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
   (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
   ∃ H : ℂ -> ℂ, H 0 = 1 /\ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) /\
     ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β /\ H β ≠ 0 /\ ‖H β‖ ^ 2 = ‖J β‖ := by
 have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
 have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
   have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
   change SimplyConnectedSpace (ball (0 : ℂ) R)
   exact inferInstance
 obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
   (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
 have ov : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
 have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
   intro he
   have H := hgp β
   simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
   exact hne β hβ H.symm
 have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
   apply gL (X ^ 2) g J _ isOpen_ball hgc hJ
   · intro β _
     simpa only [eval_pow, Polynomial.eval_X] using hgp β
   · intro β hβ
     simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
 refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
 intro β hβ
 have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, ov, div_one]
 refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
 rw [← norm_pow, hp]
theorem exists_source_jacobian_square_root (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
   ∃ H : ℂ -> ℂ, H 0 = 1 /\ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) /\
     ∀ β ∈ ball (0 : ℂ) R,
       H β ^ 2 = deriv (Φ β) z /\ H β ≠ 0 /\ ‖H β‖ ^ 2 = ‖deriv (Φ β) z‖ := by
 apply dU (fun β => deriv (Φ β) z) R hR
   (ja n hn F R Φ hF aQ hΦ cB han z hz)
   (fun β hβ => dn n hn F R hR Φ hF aQ hΦ0 hΦ cB han β z hβ hz)
 have hV : IsOpen {w | R * ‖(F 0).eval w‖ < 1} :=
   isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
 have he : Φ 0 =ᶠ[𝓝 z] fun w => w := by
   filter_upwards [hV.mem_nhds hz] with w hw
   exact hΦ0 w hw
 simpa only [deriv_id''] using he.deriv_eq
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Filter Set
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial MeasureTheory Set Metric Filter Complex
open scoped Topology ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial MeasureTheory Set Filter Complex
open scoped Topology ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV)
end EHP
end
section
open Polynomial
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca)
theorem cS (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
   IsCriticalPoint (ap p a b) z ↔
     IsCriticalPoint p (a * z + b) := by
 simp only [IsCriticalPoint, ca, mul_eq_zero,
   inv_eq_zero, pow_ne_zero _ ha, ha, false_or]
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
theorem bm (β u : ℂ) (hβ : ‖β‖ < 1) :
   u ∈ mobius β '' sphere (0 : ℂ) 1 ↔
     ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ = 1 := by
 have hs : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
   ext w; simp only [mem_sphere, dist_zero_right, mem_ofPred_eq]
 rw [hs, iV β hβ]
 change (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 ↔ _
 have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
 have he : ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ ^ 2 - 1 =
     (1 - ‖β‖ ^ 2) * ((1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re - 1) := by
   change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - conj β‖ ^ 2 - 1 = _
   simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
     Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
     Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, zero_add]
   ring
 rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
 constructor
 · intro h
   rw [h, sub_self, mul_zero] at he
   linarith
 · intro h
   rw [h, sub_self] at he
   have H := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt ht)
   linarith
def circleNormalizedPolynomial (p : ℂ[X]) (β : ℂ) (a : ℝ) : ℂ[X] :=
 ap p (a : ℂ)⁻¹ 0 - C (star β)
theorem circleNormalizedPolynomial_eval (p : ℂ[X]) (β z : ℂ) (a : ℝ) :
   (circleNormalizedPolynomial p β a).eval z =
     (a : ℂ) ^ p.natDegree * p.eval ((a : ℂ)⁻¹ * z) - star β := by
 simp only [circleNormalizedPolynomial, eval_sub, Polynomial.eval_C, dE,
   inv_pow, inv_inv, add_zero]
theorem circleNormalizedPolynomial_natDegree (p : ℂ[X]) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   (circleNormalizedPolynomial p β a).natDegree = p.natDegree := by
 rw [circleNormalizedPolynomial, natDegree_sub_C,
   bk p _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))]
theorem circleNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   (circleNormalizedPolynomial p β a).Monic := by
 have eC := bk p (a : ℂ)⁻¹ 0
   (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
 change (ap p (a : ℂ)⁻¹ 0 - C (star β)).leadingCoeff = 1
 rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
   (natDegree_pos_iff_degree_pos.mp (by simpa only [eC] using hn)))]
 exact du p hp _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
theorem cz (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
   (a : ℝ) (ha : 0 < a) (fJ : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
   lemniscate (circleNormalizedPolynomial p β a) =
     (fun z : ℂ => (a : ℂ) * z) '' (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
 have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
 have mQ : (a : ℂ) ^ p.natDegree = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
   exact_mod_cast fJ
 ext z
 simp only [mem_lemniscate, circleNormalizedPolynomial_eval, mQ]
 constructor
 · intro hz
   refine ⟨(a : ℂ)⁻¹ * z, ?_, ?_⟩
   · exact (bm β _ hβ).mpr hz
   · simp only [← mul_assoc, mul_inv_cancel₀ hac, one_mul]
 · rintro ⟨w, hw, rfl⟩
   simpa only [← mul_assoc, inv_mul_cancel₀ hac, one_mul] using
     (bm β (p.eval w) hβ).mp hw
theorem circleNormalizedPolynomial_length (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
   (a : ℝ) (ha : 0 < a) (fJ : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
   length (circleNormalizedPolynomial p β a) =
     ENNReal.ofReal a * μH[1] (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
 rw [length, cz p β hβ a ha fJ]
 have he : (fun z : ℂ => (a : ℂ) * z) ''
     (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
     (a : ℂ) • (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
   rfl
 rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (Complex.ofReal_ne_zero.mpr ha.ne')]
 simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
 congr 1
 apply NNReal.eq
 simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
   Real.coe_toNNReal a ha.le]
theorem circleNormalizedPolynomial_critical (p : ℂ[X]) (β ζ : ℂ) (a : ℝ) (ha : a ≠ 0) :
   IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
     IsCriticalPoint p ((a : ℂ)⁻¹ * ζ) := by
 have he : IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
     IsCriticalPoint (ap p (a : ℂ)⁻¹ 0) ζ := by
   simp only [circleNormalizedPolynomial, IsCriticalPoint, derivative_sub,
     derivative_C, sub_zero]
 rw [he, cS p _ _ _
   (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha)), add_zero]
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Pointwise
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal Classical
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Filter Finset
open scoped Topology BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Filter Set
open scoped Topology BigOperators ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
theorem jh (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (deformationQuotient p).natDegree = p.natDegree + 1 := by
 have hpd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
 have hl : p.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpd
 rw [deformationQuotient, div_def, natDegree_C_mul (inv_ne_zero hl),
   natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hpd),
   natDegree_mul_C (inv_ne_zero hl), natDegree_pow, natDegree_derivative]
 omega
theorem iE (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) :
   (deformationQuotient p).leadingCoeff = (p.natDegree : ℂ)⁻¹ := by
 have hd : p.derivative.degree ≤ (p ^ 2).degree := by
   apply (degree_lt_degree ?_).le
   rw [natDegree_derivative, natDegree_pow]
   omega
 rw [deformationQuotient, leadingCoeff_div hd, leadingCoeff_pow, hp.leadingCoeff,
   leadingCoeff_derivative, hp.leadingCoeff, one_pow, one_mul, one_div]
end EHP
end
section
open Polynomial Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
theorem jk (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
   AnalyticOnNhd ℂ
     (fun a : Fin n -> ℂ =>
       (G.comp (aa n a) / (aa n a).derivative).coeff j)
     univ := by
 have H := AnalyticOnNhd.eval_mvPolynomial ((aX n G).coeff j)
 convert H using 1
 all_goals try with_reducible_and_instances rfl
 funext a
 have he := congrArg (fun p : ℂ[X] => p.coeff j)
   (aY n hn G a)
 simpa only [coeff_map] using he.symm
theorem gT (n : ℕ) (hn : 0 < n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U)
   (hF : ∀ t ∈ U, (F t).Monic /\ (F t).natDegree = n)
   (hFa : ∀ j, AnalyticOnNhd ℂ (fun t => (F t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (deformationQuotient (F t)).coeff j) U := by
 let a : ℂ -> Fin n -> ℂ := fun t => Polynomial.toFn n (F t)
 have ha : AnalyticOnNhd ℂ a U := AnalyticOnNhd.pi (fun i => hFa i)
 have H := (jk n hn (X ^ 2) j).comp ha (mapsTo_univ _ _)
 apply AnalyticOnNhd.congr hU H
 intro t ht
 have he := monicFromCoefficients_toFn_of_degree (F t) n (hF t ht).1 (hF t ht).2
 change (((X ^ 2).comp (aa n (Polynomial.toFn n (F t)))) /
   (aa n (Polynomial.toFn n (F t))).derivative).coeff j = _
 simp only [he, pow_comp, X_comp, deformationQuotient]
theorem deformationQuotient_family_degree (n : ℕ) (hn : 0 < n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ)
   (hF : ∀ t ∈ U, (F t).Monic /\ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
   (deformationQuotient (F t)).natDegree = n + 1 := by
 rw [jh _ (by rw [(hF t ht).2]; exact hn), (hF t ht).2]
theorem deformationQuotient_family_top_coeff (n : ℕ) (hn : 0 < n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ)
   (hF : ∀ t ∈ U, (F t).Monic /\ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
   (deformationQuotient (F t)).coeff (n + 1) = (n : ℂ)⁻¹ := by
 rw [← deformationQuotient_family_degree n hn F U hF t ht, coeff_natDegree,
   iE _ (hF t ht).1 (by rw [(hF t ht).2]; exact hn),
   (hF t ht).2]
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
def bt (N : ℕ) (P : ℂ -> ℂ[X]) (t : ℂ) : ℂ[X] :=
 ∑ j ∈ Finset.range (N + 1), monomial j (deriv (fun u => (P u).coeff j) t)
theorem fD (N : ℕ) (P : ℂ -> ℂ[X]) (t : ℂ) (j : ℕ) :
   (bt N P t).coeff j =
     if j ≤ N then deriv (fun u => (P u).coeff j) t else 0 := by
 classical
 simp [bt, coeff_sum, coeff_monomial, Nat.lt_succ_iff]
theorem dz (N : ℕ) (P : ℂ -> ℂ[X]) (t : ℂ) :
   (bt N P t).natDegree ≤ N := by
 apply natDegree_sum_le_of_forall_le
 intro j hj
 exact (natDegree_monomial_le _).trans (by simpa only [Finset.mem_range,
   Nat.lt_succ_iff] using hj)
theorem iU (N : ℕ) (P : ℂ -> ℂ[X]) (U : Set ℂ)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (bt N P t).coeff j) U := by
 simp only [fD]
 split_ifs
 · exact (hP j).deriv
 · exact analyticOnNhd_const
theorem io (N : ℕ) (P : ℂ -> ℂ[X])
   (U : Set ℂ) (hU : IsOpen U)
   (eC : ∀ t ∈ U, (P t).natDegree ≤ N)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
   (t : ℂ) (ht : t ∈ U) (j : ℕ) :
   HasDerivAt (fun u => (P u).coeff j) (bt N P t |>.coeff j) t := by
 rw [fD]
 split_ifs with hj
 · exact (hP j t ht).differentiableAt.hasDerivAt
 · apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
   filter_upwards [hU.mem_nhds ht] with u hu
   exact coeff_eq_zero_of_natDegree_lt ((eC u hu).trans_lt (by omega))
theorem fW (N : ℕ) (P : ℂ -> ℂ[X])
   (U : Set ℂ) (hU : IsOpen U)
   (eC : ∀ t ∈ U, (P t).natDegree ≤ N)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
   (φ : ℂ -> ℂ) (φ' t : ℂ) (ht : t ∈ U) (hφ : HasDerivAt φ φ' t) :
   HasDerivAt (fun u => (P u).eval (φ u))
     ((bt N P t).eval (φ t) +
       (P t).derivative.eval (φ t) * φ') t := by
 apply bc P (bt N P t)
   φ φ' t (N + 1)
 · filter_upwards [hU.mem_nhds ht] with u hu
   exact Nat.lt_succ_of_le (eC u hu)
 · exact Nat.lt_succ_of_le (dz N P t)
 · intro j _
   exact io N P U hU eC hP t ht j
 · exact hφ
end EHP
end
section
open Polynomial Set
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
def cg (Q P : ℂ[X]) : ℂ[X] :=
 Q * P.derivative + C (1 / 2 : ℂ) * Q.derivative * P
theorem jb (Q P : ℂ[X]) (n m : ℕ)
   (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
   (cg Q P).natDegree ≤ n + m := by
 have hQ' : Q.derivative.natDegree ≤ n := by
   have H := natDegree_derivative_le Q
   omega
 apply natDegree_add_le_of_degree_le
 · by_cases hm : m = 0
   · subst m
     rw [eq_C_of_natDegree_le_zero hP, derivative_C, mul_zero, natDegree_zero]
     omega
   · have H := natDegree_mul_le (p := Q) (q := P.derivative)
     have H' := natDegree_derivative_le P
     omega
 · exact (natDegree_mul_le (p := C (1 / 2 : ℂ) * Q.derivative) (q := P)).trans
     (by simpa only [natDegree_C_mul (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
       Nat.add_le_add hQ' hP)
theorem ka (Q P : ℂ[X]) (n m : ℕ)
   (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
   (cg Q P).coeff (n + m) =
     Q.coeff (n + 1) * P.coeff m * ((m : ℂ) + ((n : ℂ) + 1) / 2) := by
 have nG : (Q * P.derivative).coeff (n + m) =
     Q.coeff (n + 1) * (P.coeff m * (m : ℂ)) := by
   by_cases hm : m = 0
   · subst m
     rw [eq_C_of_natDegree_le_zero hP, derivative_C]
     simp
   · have hPd : P.derivative.natDegree ≤ m - 1 :=
       (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
     rw [show n + m = (n + 1) + (m - 1) by omega,
       coeff_mul_add_eq_of_natDegree_le hQ hPd, coeff_derivative,
       Nat.sub_add_cancel (by omega : 1 ≤ m)]
     have nD : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
       exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
     rw [nD]
 have hQ' : Q.derivative.natDegree ≤ n := by
   have H := natDegree_derivative_le Q
   omega
 rw [cg, coeff_add, nG, mul_assoc, coeff_C_mul,
   coeff_mul_add_eq_of_natDegree_le hQ' hP, coeff_derivative]
 push_cast
 ring
theorem fn (P Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (P t * Q t).coeff j) U := by
 simp only [coeff_mul]
 exact Finset.analyticOnNhd_fun_sum _ (fun k _ => (hP k.1).mul (hQ k.2))
theorem eh (P : ℂ -> ℂ[X]) (U : Set ℂ)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (P t).derivative.coeff j) U := by
 simp only [coeff_derivative]
 exact (hP (j + 1)).mul analyticOnNhd_const
theorem jm (Q P : ℂ -> ℂ[X]) (U : Set ℂ)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (cg (Q t) (P t)).coeff j) U := by
 have hPd := eh P U hP
 have hQd := eh Q U hQ
 simp only [cg, coeff_add, mul_assoc, coeff_C_mul]
 exact (fn Q (fun t => (P t).derivative) U hQ hPd j).add
   (analyticOnNhd_const.mul
     (fn (fun t => (Q t).derivative) P U hQd hP j))
def aR (n : ℕ) (Q : ℂ -> ℂ[X]) : ℕ -> ℂ -> ℂ[X]
 | 0, _ => 1
 | k + 1, t => bt (n * k) (aR n Q k) t +
     cg (Q t) (aR n Q k t)
theorem fa (n : ℕ) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1) (k : ℕ) (t : ℂ) (ht : t ∈ U) :
   (aR n Q k t).natDegree ≤ n * k := by
 induction k with
 | zero => simp [aR]
 | succ k ih =>
   apply natDegree_add_le_of_degree_le
   · exact (dz (n * k) _ t).trans
       (by simp only [Nat.mul_succ]; omega)
   · simpa only [Nat.mul_succ, Nat.add_comm] using
       jb (Q t) (aR n Q k t) n (n * k) (hQ t ht) ih
theorem kH (n : ℕ) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (k j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (aR n Q k t).coeff j) U := by
 induction k generalizing j with
 | zero => exact analyticOnNhd_const
 | succ k ih =>
   simp only [aR, coeff_add]
   exact (iU (n * k) _ U ih j).add
     (jm Q (aR n Q k) U hQ ih j)
theorem kw (n : ℕ) (hn : 0 < n) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹)
   (k : ℕ) (t : ℂ) (ht : t ∈ U) :
   (aR n Q k t).coeff (n * k) =
     (ascPochhammer ℂ k).eval (((n : ℂ) + 1) / (2 * n)) := by
 induction k with
 | zero => simp [aR]
 | succ k ih =>
   have hd : (aR n Q k t).natDegree ≤ n * k :=
     fa n Q U hQ k t ht
   rw [aR, coeff_add,
     coeff_eq_zero_of_natDegree_lt
       ((dz (n * k) _ t).trans_lt
         (by nlinarith : n * k < n * (k + 1))), zero_add,
     show n * (k + 1) = n + n * k by ring,
     ka _ _ n (n * k) (hQ t ht) hd,
     hlead t ht, ih, ascPochhammer_succ_eval]
   have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
   push_cast
   field_simp
   <;> ring
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
theorem jB (n : ℕ) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hU : IsOpen U) (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
   (φ H : ℂ -> ℂ)
   (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
   (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
   (k : ℕ) (t : ℂ) (ht : t ∈ U) :
   iteratedDeriv k H t = (aR n Q k t).eval (φ t) * H t := by
 induction k generalizing t with
 | zero => simp [aR]
 | succ k ih =>
   have he : iteratedDeriv k H =ᶠ[𝓝 t]
       fun u => (aR n Q k u).eval (φ u) * H u := by
     filter_upwards [hU.mem_nhds ht] with u hu
     exact ih u hu
   have hp := fW (n * k) (aR n Q k)
     U hU (fa n Q U eC k)
     (kH n Q U hQ k) φ ((Q t).eval (φ t)) t ht (hφ t ht)
   rw [iteratedDeriv_succ, he.deriv_eq]
   exact (hp.mul (hH t ht)).deriv.trans (by
     simp only [aR, cg, eval_add, eval_mul, Polynomial.eval_C]
     ring)
def sourceSqrtCoefficient (n : ℕ) (Q : ℂ -> ℂ[X]) (k : ℕ) : ℂ[X] :=
 C ((k.factorial : ℂ)⁻¹) * aR n Q k 0
theorem jQ (n : ℕ) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hU : IsOpen U) (h0 : 0 ∈ U) (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
   (φ H : ℂ -> ℂ) (z : ℂ) (hφ0 : φ 0 = z) (hH0 : H 0 = 1)
   (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
   (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
   (k : ℕ) :
   iteratedDeriv k H 0 / (k.factorial : ℂ) = (sourceSqrtCoefficient n Q k).eval z := by
 rw [jB n Q U hU eC hQ φ H hφ hH k 0 h0, hφ0, hH0, mul_one]
 simp only [sourceSqrtCoefficient, eval_mul, Polynomial.eval_C, div_eq_mul_inv, mul_comm]
theorem jx (k : ℕ) (a : ℝ) :
   (ascPochhammer ℂ k).eval (a : ℂ) = Complex.ofReal ((ascPochhammer ℝ k).eval a) := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
   push_cast
   rfl
def aT (n k : ℕ) : ℝ :=
 (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) / (k.factorial : ℝ)
theorem fR (n k : ℕ) (hn : 0 < n) :
   0 < aT n k := by
 unfold aT
 exact div_pos (ascPochhammer_pos k _ (by positivity)) (by positivity)
theorem eW (n : ℕ) (hn : 0 < n)
   (Q : ℂ -> ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
   (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
   (sourceSqrtCoefficient n Q k).coeff (n * k) = (aT n k : ℂ) := by
 rw [sourceSqrtCoefficient, coeff_C_mul, kw n hn Q U eC hlead k 0 h0]
 have ha : ((n : ℂ) + 1) / (2 * n) = ((((n : ℝ) + 1) / (2 * n) : ℝ) : ℂ) := by
   push_cast
   rfl
 rw [ha, jx]
 unfold aT
 push_cast
 ring
theorem sourceSqrtCoefficient_natDegree (n : ℕ) (hn : 0 < n)
   (Q : ℂ -> ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
   (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
   (sourceSqrtCoefficient n Q k).natDegree = n * k := by
 apply natDegree_eq_of_le_of_coeff_ne_zero
 · exact (natDegree_C_mul_le _ _).trans (fa n Q U eC k 0 h0)
 · rw [eW n hn Q U h0 eC hlead k]
   exact Complex.ofReal_ne_zero.mpr (fR n k hn).ne'
theorem sourceSqrtCoefficient_leadingCoeff (n : ℕ) (hn : 0 < n)
   (Q : ℂ -> ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
   (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
   (sourceSqrtCoefficient n Q k).leadingCoeff = (aT n k : ℂ) := by
 rw [← coeff_natDegree, sourceSqrtCoefficient_natDegree n hn Q U h0 eC hlead k]
 exact eW n hn Q U h0 eC hlead k
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
theorem kG (J H A : ℂ -> ℂ) (U : Set ℂ) (hU : IsOpen U)
   (hHa : AnalyticOnNhd ℂ H U) (fJ : ∀ t ∈ U, H t ^ 2 = J t)
   (hne : ∀ t ∈ U, H t ≠ 0)
   (hJ : ∀ t ∈ U, HasDerivAt J (A t * J t) t) (t : ℂ) (ht : t ∈ U) :
   HasDerivAt H (A t / 2 * H t) t := by
 have hD := (hHa t ht).differentiableAt.hasDerivAt
 have he : (fun u => H u ^ 2) =ᶠ[𝓝 t] J := by
   filter_upwards [hU.mem_nhds ht] with u hu
   exact fJ u hu
 have hid := ((hD.pow 2).congr_of_eventuallyEq he.symm).unique (hJ t ht)
 rw [← fJ t ht] at hid
 simp only [Nat.cast_ofNat, pow_one] at hid
 have aQ : deriv H t = A t / 2 * H t := by
   apply mul_left_cancel₀ (hne t ht)
   linear_combination (1 / 2 : ℂ) * hid
 rwa [aQ] at hD
theorem source_square_root_coefficient (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1)
   (H : ℂ -> ℂ) (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
   (fJ : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) (k : ℕ) :
   iteratedDeriv k H 0 / (k.factorial : ℂ) =
     (sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z := by
 have hn0 : 0 < n := by omega
 have hFa (j : ℕ) : AnalyticOnNhd ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) :=
   (show DifferentiableOn ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) from
     fun t ht => (aQ j t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
 have hQa := gT n hn0 F _ isOpen_ball hF hFa
 have hQd (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
     (deformationQuotient (F t)).natDegree ≤ n + 1 :=
   (deformationQuotient_family_degree n hn0 F _ hF t ht).le
 have oD (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : H t ≠ 0 := by
   intro he
   have oi := dn n hn F R hR Φ
     hF aQ hΦ0 hΦ cB han t z ht hz
   rw [← fJ t ht, he, zero_pow (by norm_num : 2 ≠ 0)] at oi
   exact oi rfl
 have hHd := kG (fun t => deriv (Φ t) z) H
   (fun t => (deformationQuotient (F t)).derivative.eval (Φ t z)) _
   isOpen_ball hHa fJ oD
   (fun t ht => ep n hn F R Φ hF aQ hΦ cB han t z ht hz)
 exact jQ n (fun β => deformationQuotient (F β)) _ isOpen_ball
   (mem_ball_self hR) hQd hQa (fun t => Φ t z) H z (hΦ0 z hz) hH0
   (hΦ z hz) hHd k
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
theorem jl (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (bM : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   Φ β '' lemniscate (F 0) = (F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1) := by
 have ow (v : ℂ) (hv : ‖v‖ = 1) :
     Φ β '' {z | (F 0).eval z = v} = {z | (F β).eval z = mobius β v} := by
   apply kq
   · rw [(hF 0 (mem_ball_self hR)).2]; omega
   · rw [(hF β hβ).2]; omega
   · exact ke n hn F R hR Φ hF aQ hΦ0 hΦ cB bM β hβ v
       (by simpa only [hv, mul_one] using hR1)
 ext w
 constructor
 · rintro ⟨z, hz, rfl⟩
   have hv : ‖(F 0).eval z‖ = 1 := hz
   refine ⟨(F 0).eval z, by simpa only [mem_sphere, dist_zero_right] using hv, ?_⟩
   exact (cB z (by simpa only [hv, mul_one] using hR1) β hβ).symm
 · rintro ⟨v, hv, heq⟩
   have hv' : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
   have hw : w ∈ {z | (F β).eval z = mobius β v} := heq.symm
   rw [← ow v hv'] at hw
   obtain ⟨z, hz, rfl⟩ := hw
   refine ⟨z, ?_, rfl⟩
   change ‖(F 0).eval z‖ = 1
   rw [show (F 0).eval z = v from hz, hv']
theorem source_flow_length_formula (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (bM : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   μH[1] ((F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
     ∫⁻ z in lemniscate (F 0), (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
 rw [← jl n hn F R hR hR1 Φ hF aQ hΦ0 hΦ cB bM β hβ]
 have lK (z : ℂ) (hz : z ∈ lemniscate (F 0)) : R * ‖(F 0).eval z‖ < 1 := by
   rw [show ‖(F 0).eval z‖ = 1 from hz, mul_one]
   exact hR1
 apply ky (F 0) (by rw [(hF 0 (mem_ball_self hR)).2]; omega)
   (Φ β) (deriv (Φ β)) ((bM β hβ).mono lK)
 · intro z hz
   exact (hanalytic β hβ z (lK z hz)).hasStrictDerivAt
 · intro z hz
   exact dn n hn F R hR Φ hF aQ hΦ0 hΦ cB
     hanalytic β z hβ (lK z hz)
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
namespace EHP
export OMACombCase1.EHP (kx bi es cQ cx dP aa az af aq ay cX ct ao cb cW aE fM eT aL ax aF aw fO bC cL dM aX aY bS cU dV dG eu cr bB bZ cD bw aU bv bK bj dS ek bx bU dd ar al aJ aP dF dm av bd jq cf cw co dg dA ev ck cj cq aK cu dt eM bV ap bk du dE ca aO dY)
theorem sourceSqrtCoefficient_one (n : ℕ) (Q : ℂ -> ℂ[X]) :
   sourceSqrtCoefficient n Q 1 = C (1 / 2 : ℂ) * (Q 0).derivative := by
 simp [sourceSqrtCoefficient, aR, bt, cg]
theorem sourceSqrtCoefficient_zero (n : ℕ) (Q : ℂ -> ℂ[X]) :
   sourceSqrtCoefficient n Q 0 = 1 := by
 simp [sourceSqrtCoefficient,aR]
theorem ki (f g : ℂ[X]) (hg : g.Monic) (c : ℂ) :
   (f.comp (X + C c)) /ₘ (g.comp (X + C c)) = (f /ₘ g).comp (X + C c) := by
 have hg' : (g.comp (X + C c)).Monic := by
   change (g.comp (X + C c)).leadingCoeff = 1
   rw [← taylor_apply, leadingCoeff_taylor]
   exact hg
 apply (div_modByMonic_unique ((f /ₘ g).comp (X + C c))
   ((f %ₘ g).comp (X + C c)) hg' ?_).1
 refine ⟨?_,?_⟩
 · simpa only [add_comp,mul_comp] using congrArg (fun P : ℂ[X] => P.comp (X + C c))
     (modByMonic_add_div f g)
 · rw [←taylor_apply, ←taylor_apply, degree_taylor, degree_taylor]
   exact degree_modByMonic_lt _ hg
theorem translate_quotient (q : ℂ[X]) (n : ℕ) (hq : q.Monic) (hd : q.natDegree = n)
   (hn : 0 < n) (c : ℂ) :
   deformationQuotient (q.comp (X + C c)) =
     (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).comp (X + C c) := by
 let p := q.comp (X + C c)
 let d := C ((n : ℂ)⁻¹) * q.derivative
 have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
 have hdm : d.Monic := by
   change (C ((n : ℂ)⁻¹) * q.derivative).Monic
   rw [←hd]
   exact be q hq (by omega)
 have hdm' : (d.comp (X + C c)).Monic := by
   change (d.comp (X + C c)).leadingCoeff = 1
   rw [←taylor_apply,leadingCoeff_taylor]
   exact hdm
 have hdp : d.comp (X + C c) = C ((n : ℂ)⁻¹) * p.derivative := by
   simp [p,d,derivative_comp,mul_comp]
 have H := ki (q^2) d hdm c
 rw [pow_comp,hdp,divByMonic_eq_div _ (hdp ▸ hdm'),
   div_C_mul,inv_inv] at H
 change C (n : ℂ) * (p^2 / p.derivative) = _ at H
 apply_fun (fun f : ℂ[X] => C ((n : ℂ)⁻¹) * f) at H
 change C ((n : ℂ)⁻¹) * (C (n : ℂ) * (p^2 / p.derivative)) =
   C ((n : ℂ)⁻¹) * ((q^2 /ₘ d).comp (X+C c)) at H
 rw [←mul_assoc,←C_mul,inv_mul_cancel₀ hn',C_1,one_mul] at H
 simpa only [p,d,deformationQuotient,mul_comp,C_comp] using H
theorem modelSourceCoefficient_prod (n k : ℕ) (hn : 0 < n) :
   aT n k =
     (∏ i ∈ Finset.range k, ((1 + 1 / (n : ℝ)) / 2 + (i : ℝ))) / (k.factorial : ℝ) := by
 unfold aT
 have he : (((n : ℝ) + 1) / (2 * n)) = (1 + 1 / (n : ℝ)) / 2 := by
   have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
   field_simp
   <;> ring
 rw [he]
 congr 1
 generalize (1 + 1 / (n : ℝ)) / 2 = a
 induction k with
 | zero => simp
 | succ k ih => rw [ascPochhammer_succ_eval,Finset.prod_range_succ,ih]
end EHP
theorem cm : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
 classical
 intro n hn q hq hd hc c G hG0 hG aQ
 have hn0 : 0 < n := by omega
 have hn2 : 2 ≤ n := by omega
 have hG' (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) :
     (G β).Monic /\ (G β).natDegree = n /\ EHP.IsCentered (G β) := by
   exact ⟨(hG β hb).1,(hG β hb).2.1,by
     simpa only [EHP.IsCentered,(hG β hb).2.1] using (hG β hb).2.2⟩
 have na (z : ℂ) (hz : EHP.IsCriticalPoint (G 0) z) : ‖(G 0).eval z‖ ≤ 1 := by
   have hz' : q.derivative.IsRoot (z+c) := by
     simpa [EHP.IsCriticalPoint,hG0,derivative_comp,IsRoot,eval_comp] using hz
   simpa [hG0,eval_comp] using (hc _ hz').le
 let E := {z : ℂ | ‖q.eval z‖ = 1}
 let E₀ := EHP.lemniscate (G 0)
 have hE (z : ℂ) : z ∈ E₀ ↔ z+c ∈ E := by
   simp [E,E₀,EHP.lemniscate,hG0,eval_comp]
 have hE' (z : ℂ) : z ∈ E ↔ z-c ∈ E₀ := by
   rw [hE]
   simp
 have hEc : IsClosed E := isClosed_eq q.continuous.norm continuous_const
 have hE₀c : IsCompact E₀ := EHP.isCompact_lemniscate (G 0)
   (by rw [(hG 0 (mem_ball_self zero_lt_one)).2.1]; exact hn0)
 let Q : ℂ -> ℂ[X] := fun β => EHP.deformationQuotient (G β)
 let D : ℕ -> ℂ[X] := EHP.sourceSqrtCoefficient n Q
 let A : ℕ -> ℂ[X] := fun k => (D k).comp (X + C (-c))
 let u : ℂ -> ℂ -> ℂ := fun β z => ∑' k : ℕ, (A k).eval z * β^k
 have hAe (k : ℕ) (z : ℂ) : (A k).eval z = (D k).eval (z-c) := by
   simp [A,eval_comp,sub_eq_add_neg]
 have hG'' (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) :
     (G β).Monic /\ (G β).natDegree = n := ⟨(hG β hb).1,(hG β hb).2.1⟩
 have hQd (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) : (Q β).natDegree ≤ n+1 :=
   (EHP.deformationQuotient_family_degree n hn0 G _ hG'' β hb).le
 have hQl (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) : (Q β).coeff (n+1) = (n : ℂ)⁻¹ :=
   EHP.deformationQuotient_family_top_coeff n hn0 G _ hG'' β hb
 have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
 have ix : ∀ s : ℝ, 0 < s -> s < 1 ->
     (∀ β ∈ ball (0 : ℂ) s,
       (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal =
         ∫ z in E, ‖u β z‖ ^ 2 ∂(μH[1])) /\
     ContinuousOn (Function.uncurry u) (ball (0 : ℂ) s ×ˢ E) /\
     (∀ z ∈ E, DifferentiableOn ℂ (fun β => u β z) (ball (0 : ℂ) s) /\
       ∀ k, iteratedDeriv k (fun β => u β z) 0 / (k.factorial : ℂ) = (A k).eval z) := by
   intro s hs hs1
   obtain ⟨r,hsr,hr1⟩ := exists_between hs1
   obtain ⟨R,hrR,hR1⟩ := exists_between hr1
   have hr : 0 < r := hs.trans hsr
   have hR : 0 < R := hr.trans hrR
   have cK : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
   have hsR : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball (hsr.trans hrR).le
   have nr (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) := hG'' β (cK hβ)
   have nl (j : ℕ) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) := aQ j β (cK hβ)
   obtain ⟨Φ,hΦ0,hΦ,cB,han,bM⟩ := EHP.exists_univalent_source_flow_on_ball
     n hn2 G hG' aQ na R hR hR1
   have lK (z : ℂ) (hz : z ∈ E) : R * ‖(G 0).eval (z-c)‖ < 1 := by
     rw [show ‖(G 0).eval (z-c)‖ = 1 from (hE' z).mp hz,mul_one]
     exact hR1
   choose H hH0 hHa fJ using (fun z : E =>
     EHP.exists_source_jacobian_square_root n hn2 G R hR Φ nr nl hΦ0 hΦ cB han
       ((z : ℂ)-c) (lK z z.property))
   have mf (z : E) (k : ℕ) :
       iteratedDeriv k (H z) 0 / (k.factorial : ℂ) = (A k).eval (z : ℂ) := by
     rw [hAe]
     exact EHP.source_square_root_coefficient n hn2 G R hR Φ nr nl hΦ0 hΦ cB han
       _ (lK z z.property) (H z) (hH0 z) (hHa z) (fun b hb => (fJ z b hb).1) k
   have hU (β : ℂ) (hb : β ∈ ball (0 : ℂ) R) (z : E) :
       u β z = H z β := by
     rw [← Complex.taylorSeries_eq_on_ball' hb (hHa z).differentiableOn]
     apply tsum_congr
     intro k
     rw [←mf z k,sub_zero,div_eq_mul_inv,mul_comm ((k.factorial : ℂ)⁻¹)]
   have me : ContinuousOn (fun b => Polynomial.toFn n (G b)) (ball (0 : ℂ) R) := by
     apply continuousOn_pi.mpr
     intro j
     exact fun b hb => (nl j b hb).continuousAt.continuousWithinAt
   obtain ⟨M,hM⟩ := EHP.source_family_uniform_state_bound n (by omega) G R r hrR Φ nr me cB
   let V := {w : ℂ | R * ‖(G 0).eval w‖ < 1}
   have hV : IsOpen V := isOpen_lt (continuous_const.mul (G 0).continuous.norm) continuous_const
   have hEV : E₀ ⊆ V := by
     intro w hw
     change R * ‖(G 0).eval w‖ < 1
     rw [show ‖(G 0).eval w‖ = 1 from hw,mul_one]
     exact hR1
   obtain ⟨δ,hδ,hbuf⟩ := hE₀c.exists_cthickening_subset_open hV hEV
   have aC (b : ℂ) (hb : b ∈ sphere (0 : ℂ) r) (z : E) : ‖H z b‖ ≤ max 1 (M / δ) := by
     have hzb : (z : ℂ)-c ∈ E₀ := (hE' z).mp z.property
     have jX : closedBall ((z : ℂ)-c) δ ⊆ V :=
       (closedBall_subset_cthickening hzb δ).trans hbuf
     have hbR : b ∈ ball (0 : ℂ) R := closedBall_subset_ball hrR (sphere_subset_closedBall hb)
     have hf : DifferentiableOn ℂ (Φ b) (closure (ball ((z : ℂ)-c) δ)) := by
       rw [closure_ball _ hδ.ne']
       exact (han b hbR).differentiableOn.mono jX
     have bb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
       hf.diffContOnCl (fun w hw =>
         (norm_prod_le_iff.mp (hM b (sphere_subset_closedBall hb) w
           (jX (sphere_subset_closedBall hw)))).2)
     have ci := (fJ z b hbR).2.2
     have hle : ‖H z b‖ ^ 2 ≤ M / δ := ci.trans_le bb
     by_contra! hn
     have h1 : 1 < ‖H z b‖ := (le_max_left _ _).trans_lt hn
     have h2 : M / δ < ‖H z b‖ := (le_max_right _ _).trans_lt hn
     nlinarith [mul_pos (sub_pos.mpr h1) (lt_trans zero_lt_one h1)]
   let Cc : ℝ := max 1 (M / δ)
   have nc (z : E) (k : ℕ) : ‖(A k).eval (z : ℂ)‖ ≤ Cc / r^k := by
     rw [←mf z k,norm_div,Complex.norm_natCast]
     have hf : DifferentiableOn ℂ (H z) (closure (ball (0 : ℂ) r)) := by
       rw [closure_ball _ hr.ne']
       exact (hHa z).differentiableOn.mono (closedBall_subset_ball hrR)
     have hD := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
       hf.diffContOnCl
       (fun b hb => aC b hb z)
     apply (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mpr
     calc
       _ ≤ (k.factorial : ℝ) * Cc / r^k := hD
       _ = Cc / r^k * (k.factorial : ℝ) := by ring
   have mC : ContinuousOn (Function.uncurry u) (ball (0 : ℂ) s ×ˢ E) := by
     change ContinuousOn (fun w : ℂ × ℂ => ∑' k : ℕ, (A k).eval w.2 * w.1^k) _
     apply continuousOn_tsum (u := fun k : ℕ => Cc * (s/r)^k)
     · intro k
       exact (((A k).continuous.comp continuous_snd).mul (continuous_fst.pow k)).continuousOn
     · apply Summable.mul_left
       apply summable_geometric_of_lt_one (by positivity)
       exact (div_lt_one hr).mpr hsr
     · intro k w hw
       rw [norm_mul,norm_pow]
       have hws : ‖w.1‖ ≤ s := (show ‖w.1‖ < s from by simpa using hw.1).le
       calc
         _ ≤ (Cc / r^k) * s^k := mul_le_mul (nc ⟨w.2,hw.2⟩ k)
           (pow_le_pow_left₀ (norm_nonneg _) hws _) (pow_nonneg (norm_nonneg _) _) (by positivity)
         _ = _ := by rw [div_pow]; ring
   refine ⟨?_,mC,?_⟩
   · intro b hb
     have hbR := hsR hb
     have os := EHP.source_flow_length_formula n hn2 G R hR hR1 Φ nr nl hΦ0 hΦ cB han bM b hbR
     have nF : Isometry (fun z : ℂ => z-c) := by
       intro x y
       rw [edist_dist,edist_dist]
       congr 1
       simp [dist_eq_norm]
     have ns : Function.Surjective (fun z : ℂ => z-c) := by
       intro w
       exact ⟨w+c,by ring⟩
     have iy : (fun z : ℂ => z-c) '' E = E₀ := by
       ext w
       constructor
       · rintro ⟨z,hz,rfl⟩
         exact (hE' z).mp hz
       · intro hw
         exact ⟨w+c,(hE w).mp hw,by ring⟩
     have nW : MeasurePreserving (fun z : ℂ => z-c) (μH[1] : Measure ℂ) μH[1] :=
       ⟨nF.continuous.measurable, by
         simpa only [ns.range_eq,Measure.restrict_univ] using
           (nF.map_hausdorffMeasure (d := 1) (Or.inr ns))⟩
     have hm : MeasurableEmbedding (fun z : ℂ => z-c) :=
       nF.isClosedEmbedding.measurableEmbedding
     let f : ℂ -> ℝ := fun w => ‖u b (w+c)‖^2
     have lU := nW.setIntegral_image_emb hm f E
     rw [iy] at lU
     have lU' : ∫ w in E₀, f w ∂(μH[1]) = ∫ z in E, ‖u b z‖^2 ∂(μH[1]) := by
       simpa only [f,sub_add_cancel] using lU
     rw [←lU']
     have nH : ContinuousOn f E₀ := by
       apply ContinuousOn.pow
       apply ContinuousOn.norm
       change ContinuousOn (Function.uncurry u ∘ (fun x : ℂ => (b,x+c))) E₀
       apply mC.comp
       · exact (continuous_const.prodMk (continuous_id.add continuous_const)).continuousOn
       · intro w hw
         exact ⟨hb,(hE w).mp hw⟩
     rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun w => sq_nonneg ‖u b (w+c)‖))
       (nH.aestronglyMeasurable hE₀c.measurableSet)]
     change (μH[1] ((G b).eval ⁻¹' (EHP.mobius b '' sphere (0 : ℂ) 1))).toReal = _
     rw [os]
     congr 1
     apply setLIntegral_congr_fun hE₀c.measurableSet
     intro w hw
     have hzw : w+c ∈ E := (hE w).mp hw
     have ci := (fJ ⟨w+c,hzw⟩ b hbR).2.2
     dsimp only [f]
     rw [hU b hbR ⟨w+c,hzw⟩,ci,add_sub_cancel_right,←coe_nnnorm,ENNReal.ofReal_coe_nnreal]
   · intro z hz
     have heq : EqOn (fun b => u b z) (H ⟨z,hz⟩) (ball (0 : ℂ) R) :=
       fun b hb => hU b hb ⟨z,hz⟩
     refine ⟨((hHa ⟨z,hz⟩).differentiableOn.congr (fun b hb => heq hb)).mono hsR,?_⟩
     intro k
     have heq' : (fun b => u b z) =ᶠ[𝓝 0] H ⟨z,hz⟩ :=
       eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) (fun b hb => heq hb)
     rw [heq'.iteratedDeriv_eq]
     exact mf ⟨z,hz⟩ k
 refine ⟨u,A,?_,?_,?_,?_,?_,?_⟩
 · intro b hb
   obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖b‖<1 by simpa using hb)
   exact (ix s ((norm_nonneg _).trans_lt hbs) hs1).1 b (by simpa using hbs)
 · intro w hw
   obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖w.1‖<1 by simpa using hw.1)
   have hs := (norm_nonneg _).trans_lt hbs
   apply ((ix s hs hs1).2.1 w ⟨by simpa using hbs,hw.2⟩).mono_of_mem_nhdsWithin
   have kr : ball (0 : ℂ) s ×ˢ (univ : Set ℂ) ∈ 𝓝 w :=
     (isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hbs,mem_univ _⟩
   filter_upwards [nhdsWithin_le_nhds kr,self_mem_nhdsWithin] with x hx hx'
   exact ⟨hx.1,hx'.2⟩
 · intro z hz
   refine ⟨?_, (ix (1/2) (by norm_num) (by norm_num)).2.2 z hz |>.2⟩
   intro b hb
   obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖b‖<1 by simpa using hb)
   have H := ((ix s ((norm_nonneg _).trans_lt hbs) hs1).2.2 z hz).1
   exact (H.differentiableAt (isOpen_ball.mem_nhds (by simpa using hbs))).differentiableWithinAt
 · simp [A,D,EHP.sourceSqrtCoefficient_zero]
 · dsimp only [A,D,Q]
   rw [EHP.sourceSqrtCoefficient_one,hG0,EHP.translate_quotient q n hq hd hn0 c]
   rw [derivative_comp]
   simp only [derivative_add, derivative_X, derivative_C,add_zero,mul_one]
   simp only [mul_comp,C_comp,comp_assoc]
   have hX : (X + C c : ℂ[X]).comp (X + C (-c)) = X := by simp
   rw [hX,comp_X,one_comp,one_mul]
 · intro k
   have eC := EHP.sourceSqrtCoefficient_natDegree n hn0 Q _ h0 hQd hQl k
   have hlc := EHP.sourceSqrtCoefficient_leadingCoeff n hn0 Q _ h0 hQd hQl k
   change ((D k).comp (X + C (-c))).natDegree = n*k /\
     ((D k).comp (X + C (-c))).leadingCoeff = _
   rw [←taylor_apply,natDegree_taylor,leadingCoeff_taylor]
   exact ⟨eC,hlc.trans (congrArg Complex.ofReal (EHP.modelSourceCoefficient_prod n k hn0))⟩
end
end
end OMACombCase2
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
 OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.main OMACombCase1.cn OMACombCase2.cm
