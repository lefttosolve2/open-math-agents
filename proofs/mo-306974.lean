import OMAStatements.S_mo_306974
import Mathlib

namespace SurgeMO306974
open OMA.S_mo_306974 OMA.S_mo_306974.SitePercolation OMA.S_mo_306974.AnimalBulk
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical BigOperators ENNReal

lemma law {V : Type*} [Fintype V] (p : unitInterval) (S T : Finset V)
    (h : Disjoint S T) :
    (siteLaw p).real {ω | prescribed S T ω} = (p : ℝ)^S.card * (1-(p : ℝ))^T.card := by
  let E : V → Set Bool := fun i => if i ∈ S then {true} else if i ∈ T then {false} else univ
  have hE : {ω | prescribed S T ω} = Set.pi univ E := by
    ext ω
    simp only [mem_setOf_eq, Set.mem_pi, mem_univ, true_implies, prescribed]
    constructor
    · rintro ⟨hs,ht⟩ i
      by_cases hiS : i ∈ S
      · simpa [E, hiS] using hs i hiS
      · by_cases hiT : i ∈ T
        · simpa [E, hiS, hiT] using ht i hiT
        · simp [E, hiS, hiT]
    · intro hw
      exact ⟨fun i hi => by simpa [E, hi] using hw i,
        fun i hi => by
          have hs : i ∉ S := fun hs => Finset.disjoint_left.mp h hs hi
          simpa [E, hs, hi] using hw i⟩
  rw [hE, measureReal_def, siteLaw, Measure.pi_pi, ENNReal.toReal_prod]
  rw [← Finset.prod_subset (Finset.subset_univ (S ∪ T))]
  · rw [Finset.prod_union h]
    congr 1
    · trans ∏ i ∈ S, (p : ℝ)
      · apply Finset.prod_congr rfl
        intro i hi
        rw [show E i = {true} by simp [E, hi], ← measureReal_def]
        exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp) (by simp)
      · simp
    · trans ∏ i ∈ T, (1-(p : ℝ))
      · apply Finset.prod_congr rfl
        intro i hi
        have hs : i ∉ S := fun hs => Finset.disjoint_left.mp h hs hi
        rw [show E i = {false} by simp [E, hi, hs], ← measureReal_def]
        exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) (by simp)
      · simp
  · intro i _ hi
    have hs : i ∉ S := fun hs => hi (Finset.mem_union_left _ hs)
    have ht : i ∉ T := fun ht => hi (Finset.mem_union_right _ ht)
    simp [E, hs, ht]

lemma shift_card (d : Site) (A : Shape) : (shift d A).card = A.card :=
  Finset.card_image_of_injective _ fun _ _ h => add_left_cancel h

lemma shift_disjoint (d : Site) (A : Shape) : Disjoint (shift d A) (shift d (boundary A)) := by
  refine Finset.disjoint_left.2 ?_
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy
  have hab' : b = a := add_left_cancel hab
  subst b
  exact (Finset.mem_sdiff.mp hb).2 ha

lemma event_real (p : unitInterval) (L : ℕ) (A : Shape) (d : Site) :
    (siteLaw p).real (event L A d) =
      (p : ℝ)^((shift d A).subtype (· ∈ window L)).card *
      (1-(p : ℝ))^((shift d (boundary A)).subtype (· ∈ window L)).card := by
  unfold event
  apply law
  exact Finset.disjoint_left.2 (fun x hx hy =>
    Finset.disjoint_left.mp (shift_disjoint d A) (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy))

local instance probSite {V : Type*} [Fintype V] (p : unitInterval) :
    IsProbabilityMeasure (siteLaw (V := V) p) := by unfold siteLaw; infer_instance

lemma decompose (p : unitInterval) (k L : ℕ) :
    meanCount k p L = ∑ A ∈ animals k, ∑ d ∈ placements L (sides A).1 (sides A).2,
      (siteLaw p).real (event L A d) := by
  unfold meanCount countAt
  simp only [Finset.card_filter, Nat.cast_sum]
  have ei (A d) (ω : ↥(window L) → Bool) :
      (↑(if ω ∈ event L A d then 1 else 0 : ℕ) : ℝ) = (event L A d).indicator 1 ω := by
    by_cases hw : ω ∈ event L A d <;> simp [hw]
  simp_rw [ei]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro A hA
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl fun d _ => integral_indicator_one ((Set.toFinite _).measurableSet)
end SurgeMO306974

namespace SurgeMO306974
open OMA.S_mo_306974 OMA.S_mo_306974.AnimalBulk
open scoped Classical

def Normal (A : Shape) : Prop :=
  (∀ z ∈ A, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧ (∃ z ∈ A, z.1 = 0) ∧ (∃ z ∈ A, z.2 = 0)

lemma lower_mem {s : Finset ℤ} (h : s.Nonempty) : lower s ∈ s := by
  simpa only [lower, dif_pos h] using s.min'_mem h

lemma lower_le {s : Finset ℤ} {z : ℤ} (hz : z ∈ s) : lower s ≤ z := by
  simpa only [lower, dif_pos (show s.Nonempty from ⟨z,hz⟩)] using s.min'_le z hz

lemma canon_normal {A : Shape} (h : A.Nonempty) : Normal (canon A) := by
  unfold Normal canon shift
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hx1 := lower_le (Finset.mem_image_of_mem Prod.fst hx)
    have hx2 := lower_le (Finset.mem_image_of_mem Prod.snd hx)
    change 0 ≤ -lower (A.image Prod.fst) + x.1 ∧ 0 ≤ -lower (A.image Prod.snd) + x.2
    omega
  · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (lower_mem (h.image Prod.fst))
    refine ⟨_, Finset.mem_image_of_mem _ hx, ?_⟩
    change -lower (A.image Prod.fst) + x.1 = 0
    omega
  · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (lower_mem (h.image Prod.snd))
    refine ⟨_, Finset.mem_image_of_mem _ hx, ?_⟩
    change -lower (A.image Prod.snd) + x.2 = 0
    omega

lemma members (k : ℕ) {A : Shape} (hA : A ∈ animals k) : A.card = k ∧ Normal A := by
  induction k using Nat.twoStepInduction generalizing A with
  | zero => simp [animals] at hA
  | one =>
    have he : A = {(0,0)} := by simpa [animals] using hA
    subst A
    simp [Normal]
  | more k ih0 ih1 =>
    have hB := Finset.mem_biUnion.mp hA
    obtain ⟨B,hB,hA⟩ := hB
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hA
    have hn := (Finset.mem_sdiff.mp hz).2
    have hc := (ih1 hB).1
    exact ⟨by simp [canon, shift_card, Finset.card_insert_of_notMem hn, hc],
      canon_normal ⟨z,Finset.mem_insert_self _ _⟩⟩

lemma tight_exists {A : Shape} (h : Normal A) : ∃ w h, Tight A w h := by
  obtain ⟨hb, ⟨x,hx,hx0⟩, ⟨y,hy,hy0⟩⟩ := h
  let r := (A.image Prod.fst).max' ⟨x.1, Finset.mem_image_of_mem _ hx⟩
  let s := (A.image Prod.snd).max' ⟨y.2, Finset.mem_image_of_mem _ hy⟩
  obtain ⟨u,hu,hur⟩ := Finset.mem_image.mp (show r ∈ A.image Prod.fst from Finset.max'_mem _ _)
  obtain ⟨v,hv,hvs⟩ := Finset.mem_image.mp (show s ∈ A.image Prod.snd from Finset.max'_mem _ _)
  have hr : 0 ≤ r := hur ▸ (hb u hu).1
  have hs : 0 ≤ s := hvs ▸ (hb v hv).2
  refine ⟨(r+1).toNat,(s+1).toNat,?_,⟨x,hx,hx0⟩,⟨y,hy,hy0⟩,⟨u,hu,?_⟩,⟨v,hv,?_⟩⟩
  · intro z hz
    have hz1 : z.1 ≤ r := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)
    have hz2 : z.2 ≤ s := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)
    obtain ⟨hz3,hz4⟩ := hb z hz
    omega
  · omega
  · omega

lemma sides_tight {A : Shape} (h : Normal A) : Tight A (sides A).1 (sides A).2 := by
  have he := tight_exists h
  simpa only [sides, dif_pos he] using he.choose_spec.choose_spec

lemma offsets_bnd {z : Site} (hz : z ∈ offsets) :
    -1 ≤ z.1 ∧ z.1 ≤ 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1 := by
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h|h|h|h|h|h|h|h <;> subst z <;> norm_num

lemma boundary_bnd {A : Shape} {w h : ℕ} (ht : Tight A w h) {z : Site} (hz : z ∈ boundary A) :
    -1 ≤ z.1 ∧ z.1 ≤ w ∧ -1 ≤ z.2 ∧ z.2 ≤ h := by
  obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz).1
  obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h1,h2,h3,h4⟩ := ht.box x hx
  obtain ⟨hx1,hx2,hx3,hx4⟩ := offsets_bnd ho
  change -1 ≤ x.1 + o.1 ∧ x.1 + o.1 ≤ w ∧ -1 ≤ x.2 + o.2 ∧ x.2 + o.2 ≤ h
  omega

noncomputable def interior (L w h : ℕ) : Finset Site :=
  (Finset.Ico (1:ℤ) ((L:ℤ)-w)) ×ˢ (Finset.Ico (1:ℤ) ((L:ℤ)-h))

lemma interior_sub (L w h : ℕ) : interior L w h ⊆ placements L w h := by
  intro d hd
  simp only [interior, placements, Finset.mem_product, Finset.mem_Ico] at hd ⊢
  omega

lemma occ_sub {A : Shape} {L w h : ℕ} {d : Site} (ht : Tight A w h)
    (hd : d ∈ placements L w h) : shift d A ⊆ window L := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h1,h2,h3,h4⟩ := ht.box x hx
  simp only [placements, window, Finset.mem_product, Finset.mem_Ico] at hd ⊢
  change (0 ≤ d.1 + x.1 ∧ d.1 + x.1 < L) ∧ (0 ≤ d.2 + x.2 ∧ d.2 + x.2 < L)
  omega

lemma off_sub {A : Shape} {L w h : ℕ} {d : Site} (ht : Tight A w h)
    (hd : d ∈ interior L w h) : shift d (boundary A) ⊆ window L := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h1,h2,h3,h4⟩ := boundary_bnd ht hx
  simp only [interior, window, Finset.mem_product, Finset.mem_Ico] at hd ⊢
  change (0 ≤ d.1 + x.1 ∧ d.1 + x.1 < L) ∧ (0 ≤ d.2 + x.2 ∧ d.2 + x.2 < L)
  omega

lemma clipped_le (L : ℕ) (d : Site) (A : Shape) :
    ((shift d A).subtype (· ∈ window L)).card ≤ A.card := by
  rw [Finset.card_subtype, ← shift_card d A]
  exact Finset.card_filter_le _ _

lemma clipped_eq {L : ℕ} {d : Site} {A : Shape} (h : shift d A ⊆ window L) :
    ((shift d A).subtype (· ∈ window L)).card = A.card := by
  rw [Finset.card_subtype, Finset.filter_eq_self.2 h, shift_card]
end SurgeMO306974

namespace SurgeMO306974
open OMA.S_mo_306974 OMA.S_mo_306974.SitePercolation OMA.S_mo_306974.AnimalBulk
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Topology

lemma ratio (u v : ℤ) : Tendsto (fun L : ℕ => ((L : ℝ) + u) * ((L : ℝ) + v) / (L : ℝ)^2)
    atTop (𝓝 1) := by
  have t (c : ℤ) : Tendsto (fun L : ℕ => 1 + (c : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).const_add 1
  refine (by simpa only [one_mul] using (t u).mul (t v) : Tendsto _ _ _).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  try dsimp
  field_simp [hn] <;> ring

lemma placement_ratio (w h : ℕ) : Tendsto
    (fun L : ℕ => ((placements L w h).card : ℝ) / (L : ℝ)^2) atTop (𝓝 1) := by
  apply (ratio (1-(w:ℤ)) (1-(h:ℤ))).congr'
  filter_upwards [eventually_ge_atTop (w+h+2)] with L hl
  simp only [placements, Finset.card_product, Nat.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  have hw : (0:ℤ) ≤ L+1-(w:ℤ) := by omega
  have hh : (0:ℤ) ≤ L+1-(h:ℤ) := by omega
  have ew : ((Finset.Ico (0:ℤ) (L+1-(w:ℤ))).card : ℝ) = ((L+1-(w:ℤ)-0 : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Ico_of_le _ _ hw)
  have eh : ((Finset.Ico (0:ℤ) (L+1-(h:ℤ))).card : ℝ) = ((L+1-(h:ℤ)-0 : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Ico_of_le _ _ hh)
  rw [ew, eh]
  push_cast
  ring

lemma interior_ratio (w h : ℕ) : Tendsto
    (fun L : ℕ => ((interior L w h).card : ℝ) / (L : ℝ)^2) atTop (𝓝 1) := by
  apply (ratio (-(w:ℤ)-1) (-(h:ℤ)-1)).congr'
  filter_upwards [eventually_ge_atTop (w+h+2)] with L hl
  simp only [interior, Finset.card_product, Nat.cast_mul, Int.cast_sub, Int.cast_one,
    Int.cast_neg, Int.cast_natCast]
  have hw : (1:ℤ) ≤ L-(w:ℤ) := by omega
  have hh : (1:ℤ) ≤ L-(h:ℤ) := by omega
  have ew : ((Finset.Ico (1:ℤ) (L-(w:ℤ))).card : ℝ) = ((L-(w:ℤ)-1 : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Ico_of_le _ _ hw)
  have eh : ((Finset.Ico (1:ℤ) (L-(h:ℤ))).card : ℝ) = ((L-(h:ℤ)-1 : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Ico_of_le _ _ hh)
  rw [ew, eh]
  push_cast
  ring

noncomputable def chance (p : unitInterval) (k : ℕ) (A : Shape) : ℝ :=
  (p : ℝ)^k * (1-(p : ℝ))^(boundary A).card

local instance probSiteBulk {V : Type*} [Fintype V] (p : unitInterval) :
    IsProbabilityMeasure (siteLaw (V := V) p) := by unfold siteLaw; infer_instance

lemma shape_limit (p : unitInterval) (k : ℕ) (A : Shape) (hA : A ∈ animals k) :
    Tendsto (fun L : ℕ => (∑ d ∈ placements L (sides A).1 (sides A).2,
      (siteLaw p).real (event L A d)) / (L : ℝ)^2) atTop (𝓝 (chance p k A)) := by
  let w := (sides A).1
  let h := (sides A).2
  let P := chance p k A
  have ht : Tight A w h := sides_tight (members k hA).2
  have hc : A.card = k := (members k hA).1
  have teq (L : ℕ) (d : Site) (hd : d ∈ interior L w h) :
      (siteLaw p).real (event L A d) = P := by
    rw [event_real, clipped_eq (occ_sub ht (interior_sub L w h hd)), clipped_eq (off_sub ht hd), hc]
    rfl
  have tl (L : ℕ) : (∑ d ∈ interior L w h, (siteLaw p).real (event L A d)) =
      ((interior L w h).card : ℝ) * P := by
    rw [Finset.sum_congr rfl fun d hd => teq L d hd]
    simp
  have tr := (interior_ratio w h).mul_const P
  have tr' := (placement_ratio w h).sub (interior_ratio w h)
  have tlo : Tendsto (fun L : ℕ => ((interior L w h).card : ℝ) / (L : ℝ)^2 * P)
      atTop (𝓝 P) := by simpa only [one_mul] using tr
  have thi : Tendsto (fun L : ℕ => ((interior L w h).card : ℝ) / (L : ℝ)^2 * P +
      (((placements L w h).card : ℝ) / (L : ℝ)^2 - ((interior L w h).card : ℝ) / (L : ℝ)^2))
      atTop (𝓝 P) := by simpa only [sub_self, add_zero] using tlo.add tr'
  refine tlo.squeeze' thi (Eventually.of_forall fun L => ?_) (Eventually.of_forall fun L => ?_)
  · try dsimp
    rw [div_mul_eq_mul_div, ← tl]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (interior_sub L w h) (fun _ _ _ => measureReal_nonneg)
  · try dsimp
    have H := Finset.sum_sdiff (interior_sub L w h)
      (f := fun d => (siteLaw p).real (event L A d))
    rw [tl] at H
    have HB : (∑ d ∈ (placements L w h \ interior L w h), (siteLaw p).real (event L A d)) ≤
        ((placements L w h).card : ℝ) - ((interior L w h).card : ℝ) := by
      calc
        _ ≤ ∑ _d ∈ (placements L w h \ interior L w h), (1:ℝ) :=
          Finset.sum_le_sum fun d _ => measureReal_le_one
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset (interior_sub L w h),
            Nat.cast_sub (Finset.card_le_card (interior_sub L w h))]
    rw [← H, add_div, div_mul_eq_mul_div, ← sub_div]
    linarith [div_le_div_of_nonneg_right HB (sq_nonneg (L:ℝ))]

lemma bulk (k : ℕ) (p : unitInterval) : Tendsto
    (fun L : ℕ => meanCount k p L / (L : ℝ)^2) atTop (𝓝 (density k p)) := by
  simp only [decompose, Finset.sum_div, density]
  apply tendsto_finsetSum
  intro A hA
  simpa only [Finset.sum_div, chance] using shape_limit p k A hA
end SurgeMO306974

namespace SurgeMO306974
open OMA.S_mo_306974

abbrev counts (k : ℕ) := (animals k).val.map (fun A => (boundary A).card)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma h1 : counts 1 = ([8] : List ℕ) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma h2 : counts 2 = ([10,10,12,12] : List ℕ) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma h3 : counts 3 = (((List.replicate 6 12) ++ List.replicate 8 14 ++
    List.replicate 4 15 ++ List.replicate 2 16 : List ℕ) : Multiset ℕ) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma h4 : counts 4 = ((([12] ++ List.replicate 18 14 ++ List.replicate 8 15 ++
    List.replicate 28 16 ++ List.replicate 21 17 ++ List.replicate 24 18 ++
    List.replicate 8 19 ++ List.replicate 2 20 : List ℕ) : Multiset ℕ)) := by decide +kernel
end SurgeMO306974

namespace SurgeMO306974
open OMA.S_mo_306974 OMA.S_mo_306974.AnimalBulk
open Filter
open scoped Classical BigOperators Topology

lemma density_map (k : ℕ) (p : ℝ) :
    density k p = ((counts k).map (fun n => p^k * (1-p)^n)).sum := by
  simp only [density, Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]

lemma smaller (p : ℝ) (hp : 0 < p) (hp' : p < 1) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
    density (k+1) p < density k p := by
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have t : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases t with rfl | rfl | rfl
  · apply sub_pos.mp
    change 0 < density 1 p - density 2 p
    have H : density 1 p - density 2 p =
        p^1 * (1-p)^8 * (1 * p^0 * (1-p)^5 + 1 * p^1 * (1-p)^4 + 6 * p^2 * (1-p)^3 + 8 * p^3 * (1-p)^2 + 5 * p^4 * (1-p)^1 + 1 * p^5 * (1-p)^0) := by
      rw [density_map, density_map, h1, h2]
      simp only [Multiset.map_coe, Multiset.sum_coe, List.map_append, List.sum_append,
        List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      push_cast
      ring
    rw [H]
    positivity
  · apply sub_pos.mp
    change 0 < density 2 p - density 3 p
    have H : density 2 p - density 3 p =
        p^2 * (1-p)^10 * (4 * p^0 * (1-p)^7 + 4 * p^1 * (1-p)^6 + 18 * p^2 * (1-p)^5 + 46 * p^3 * (1-p)^4 + 56 * p^4 * (1-p)^3 + 38 * p^5 * (1-p)^2 + 14 * p^6 * (1-p)^1 + 2 * p^7 * (1-p)^0) := by
      rw [density_map, density_map, h2, h3]
      simp only [Multiset.map_coe, Multiset.sum_coe, List.map_append, List.sum_append,
        List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      push_cast
      ring
    rw [H]
    positivity
  · apply sub_pos.mp
    change 0 < density 3 p - density 4 p
    have H : density 3 p - density 4 p =
        p^3 * (1-p)^12 * (20 * p^0 * (1-p)^9 + 34 * p^1 * (1-p)^8 + 77 * p^2 * (1-p)^7 + 251 * p^3 * (1-p)^6 + 477 * p^4 * (1-p)^5 + 542 * p^5 * (1-p)^4 + 392 * p^6 * (1-p)^3 + 178 * p^7 * (1-p)^2 + 46 * p^8 * (1-p)^1 + 5 * p^9 * (1-p)^0) := by
      rw [density_map, density_map, h3, h4]
      simp only [Multiset.map_coe, Multiset.sum_coe, List.map_append, List.sum_append,
        List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      push_cast
      ring
    rw [H]
    positivity

end SurgeMO306974

open Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_306974.main := by
  refine ⟨SurgeMO306974.bulk, ?_⟩
  intro p hp hp' k hk hk'
  have hd := SurgeMO306974.smaller (p : ℝ) hp hp' k hk hk'
  refine ⟨hd, ?_⟩
  filter_upwards [(SurgeMO306974.bulk (k+1) p).eventually_lt (SurgeMO306974.bulk k p) hd,
    eventually_ge_atTop (1:ℕ)] with L hL hpos
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (L : ℝ)^2)).mp hL
