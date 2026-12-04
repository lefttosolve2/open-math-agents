import OMAStatements.S_arxiv_2112_05094

section
open Filter Topology OMA.S_arxiv_2112_05094
theorem weakSingletonOfScalars {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : ℕ → H) (hx : ∀ v : H, Tendsto (fun n => inner ℝ (x n) v) atTop (𝓝 0)) : weakLimits x = {0} := by
  ext w
  constructor
  · rintro ⟨φ,hφ,hw⟩
    have h := tendsto_nhds_unique (hw w) ((hx w).comp hφ.tendsto_atTop)
    simpa using h
  · rintro rfl
    exact ⟨id,strictMono_id, fun v => by simpa using hx v⟩
end

section
open Filter Topology OMA.S_arxiv_2112_05094
theorem submoduleInternal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Set H} (hs : ∃ S : Submodule ℝ H, IsClosed (S : Set H) ∧ s = S) : ∀ a ∈ s, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ s := by
  obtain ⟨S,_,rfl⟩ := hs
  intro a ha
  exact ⟨1,one_pos,S.smul_mem _ ha⟩
end

open Filter Topology

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem pred_proj {C : Set H} (hc : Convex ℝ C) {u p : H} (hp : p ∈ C) (h : ∀ y ∈ C, ‖u-p‖ ≤ ‖u-y‖) {a : H} (ha : a ∈ C) : ‖p-a‖^2 + ‖u-p‖^2 ≤ ‖u-a‖^2 := by
  haveI : Nonempty C := ⟨⟨p,hp⟩⟩
  have e : ‖u-p‖ = ⨅ w : C, ‖u-(w:H)‖ := le_antisymm (le_ciInf fun w => h w w.property) (ciInf_le (f := fun w : C => ‖u-(w:H)‖) ⟨0, by rintro _ ⟨w,rfl⟩; positivity⟩ ⟨p,hp⟩)
  have hh := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp e a ha
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at hh
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  linarith

end

section
open Filter Topology OMA.S_arxiv_2112_05094
open Filter Topology
theorem boundedScalarUltra {α : Type*} (U : Ultrafilter α) (f : α → ℝ) (C : ℝ) (h : ∀ n, |f n| ≤ C) : ∃ y, |y| ≤ C ∧ Tendsto f (U : Filter α) (𝓝 y) := by
  have hm : (↑(U.map f) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    apply Filter.le_principal_iff.mpr
    change ∀ᶠ n in (U : Filter α), f n ∈ Set.Icc (-C) C
    exact Filter.Eventually.of_forall (fun n => abs_le.mp (h n))
  obtain ⟨y,hy,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
  exact ⟨y,abs_le.mpr hy,ht⟩
end

section
open Filter Topology OMA.S_arxiv_2112_05094
open Filter Topology
theorem weakUltraExists {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (U : Ultrafilter α) (x : α → H) (C : ℝ) (hb : ∀ n, ‖x n‖ ≤ C) : ∃ w : H, ∀ v : H, Tendsto (fun n => inner ℝ (x n) v) (U : Filter α) (𝓝 (inner ℝ w v)) := by
  have h (v : H) := boundedScalarUltra U (fun n => inner ℝ (x n) v) (C * ‖v‖) (fun n => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)))
  choose f hf ht using h
  let L : H →ₗ[ℝ] ℝ := { toFun := f, map_add' := fun a b => tendsto_nhds_unique (ht _) (by simpa only [inner_add_right] using (ht a).add (ht b)), map_smul' := fun c a => tendsto_nhds_unique (ht _) (by simpa [real_inner_smul_right] using (ht a).const_mul c) }
  let T := L.mkContinuous C (fun v => hf v)
  obtain ⟨w,hw⟩ := (InnerProductSpace.toDual ℝ H).surjective T
  refine ⟨w, fun v => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply (x := w), hw]
  exact ht v
end

theorem energy_antisymm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w w' : H} (h₁ : ‖w'‖ ^ 2 ≥ ‖w‖ ^ 2 + ‖w-w'‖ ^ 2)
    (h₂ : ‖w‖ ^ 2 ≥ ‖w'‖ ^ 2 + ‖w-w'‖ ^ 2) : w = w' := by
  have hz : ‖w-w'‖ ^ 2 = 0 := by nlinarith
  have hn : ‖w-w'‖ = 0 := (sq_eq_zero_iff).mp hz
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem pred_eq_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {w z : H}
    (h : inner ℝ w w ≤ inner ℝ z w) {l : ℝ} (hl : 0 < l) (g : inner ℝ w ((-l) • z) ≤ inner ℝ z ((-l) • z)) : w = z := by
  rw [real_inner_smul_right, real_inner_smul_right] at g
  rw [real_inner_self_eq_norm_sq, real_inner_comm] at h
  rw [real_inner_self_eq_norm_sq] at g
  have h' : ‖z‖^2 ≤ inner ℝ w z := by nlinarith
  apply energy_antisymm <;> rw [norm_sub_sq_real] <;> linarith

theorem pred_first {p q : ℕ} {P : ℕ → Prop} (h : ∃ t, p < t ∧ t ≤ q ∧ P t) : ∃ r, p ≤ r ∧ r < q ∧ P (r+1) ∧ ∀ t, p < t → t ≤ r → ¬P t := by
  classical
  let m := Nat.find h
  have hm : p < m ∧ m ≤ q ∧ P m := Nat.find_spec h
  refine ⟨m-1, by omega, by omega, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hm.2.2, ?_⟩
  intro t pt tr ht
  have := Nat.find_min' h (show p < t ∧ t ≤ q ∧ P t from ⟨pt,by omega,ht⟩)
  change m ≤ t at this
  omega

theorem pred_last {p q : ℕ} {P : ℕ → Prop} (h : ∃ t, p < t ∧ t ≤ q ∧ P t) : ∃ r, p < r ∧ r ≤ q ∧ P r ∧ ∀ t, r < t → t ≤ q → ¬P t := by
  classical
  obtain ⟨t,pt,tq,ht⟩ := h
  let s := (Finset.Ioc p q).filter P
  have hn : s.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pt,tq⟩,ht⟩⟩
  have hm := Finset.mem_filter.mp (s.max'_mem hn)
  exact ⟨_, (Finset.mem_Ioc.mp hm.1).1,(Finset.mem_Ioc.mp hm.1).2,hm.2,fun t' h' hq hp => (not_le.mpr h') (s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_trans (Finset.mem_Ioc.mp hm.1).1 h', hq⟩,hp⟩))⟩

theorem mem_singleton_zero_eq {H : Type*} [Zero H] {x : H} (h : x ∈ ({0} : Set H)) : x = 0 := by
  simpa using h

theorem pred_common {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ} {A : Fin K → Set H} (hc : ∀ k, Convex ℝ (A k)) (h0 : ∀ k, 0 ∈ A k) (hi : ∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k) (J : Finset (Fin K)) {a : H} (ha : ∀ k ∈ J, a ∈ A k) : ∃ l : ℝ, 0 < l ∧ ∀ k ∈ J, (-l) • a ∈ A k := by
  classical
  have shrink {k} {s t : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hts : t ≤ s) (hm : (-s) • a ∈ A k) : (-t) • a ∈ A k := by
    have hh := hc k (h0 k) hm (sub_nonneg.mpr ((div_le_one hs).mpr hts)) (div_nonneg ht hs.le) (show 1 - t/s + t/s = 1 by ring)
    simpa [smul_smul, div_mul_cancel₀ _ hs.ne'] using hh
  induction J using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert k J hk ih =>
    obtain ⟨s,hs,hm⟩ := hi k a (ha k (by simp))
    obtain ⟨t,ht,hn⟩ := ih fun j hj => ha j (by simp [hj])
    exact ⟨min s t, lt_min hs ht, fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e ▸ shrink (lt_min hs ht).le hs (min_le_left ..) hm) (fun hj => shrink (lt_min hs ht).le ht (min_le_right ..) (hn j hj))⟩

section
open Filter Topology OMA.S_arxiv_2112_05094
open Filter Topology
end

section
open Filter Topology OMA.S_arxiv_2112_05094
open Filter Topology
theorem singleton_intersection_zero {H : Type*} [Zero H] {K : ℕ} {A : Fin K → Set H}
    (hA : (⋂ k, A k) = ({0} : Set H)) {x : H} (hx : ∀ k, x ∈ A k) : x = 0 := by
  apply mem_singleton_zero_eq
  rw [← hA]
  exact Set.mem_iInter.mpr hx
end

section
open Filter Topology OMA.S_arxiv_2112_05094
open Filter Topology
theorem weakMemClosedConvex {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {F : Filter α} [NeBot F] {x : α → H} {w : H} {C : Set H} (hc : Convex ℝ C) (hs : IsClosed C) (hm : ∀ᶠ n in F, x n ∈ C) (ht : ∀ v : H, Tendsto (fun n => inner ℝ (x n) v) F (𝓝 (inner ℝ w v))) : w ∈ C := by
  by_contra hn
  obtain ⟨f,c,hfc,hcf⟩ := geometric_hahn_banach_closed_point hc hs hn
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  simp only [InnerProductSpace.toDual_apply_apply] at hfc hcf
  have hle := le_of_tendsto (ht v) (hm.mono fun n hn => (real_inner_comm _ _).le.trans (hfc _ hn).le)
  rw [real_inner_comm] at hcf
  exact (not_lt_of_ge hle) hcf
end

open Filter Topology

def predRange {K : ℕ} (i : ℕ → Fin K) (J : Finset (Fin K)) (s t : ℕ) := s ≤ t ∧ ∀ n, s < n → n ≤ t → i n ∈ J

theorem pred_interval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ} {A : Fin K → Set H} (hc : ∀ k, Convex ℝ (A k)) (h0 : ∀ k, 0 ∈ A k) (hi : ∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k) (U : Ultrafilter ℕ) (i : ℕ → Fin K) (W : (ℕ → ℕ) → H)
    (hit : ∀ p : ℕ → ℕ, Tendsto p (U : Filter ℕ) atTop → ∀ k, (∀ᶠ n in U, i (p n) = k) → W p ∈ A k)
    (step : ∀ p : ℕ → ℕ, Tendsto p (U : Filter ℕ) atTop → ∀ k, (∀ᶠ n in U, i (p n + 1) = k) → W p ∈ A k)
    (fejer : ∀ (J : Finset (Fin K)) (p q : ℕ → ℕ), Tendsto p (U : Filter ℕ) atTop → (∀ᶠ n in U, predRange i J (p n) (q n)) → ∀ a, (∀ k ∈ J, a ∈ A k) → inner ℝ (W p) a ≤ inner ℝ (W q) a) :
    ∀ J (p q : ℕ → ℕ), Tendsto p (U : Filter ℕ) atTop → (∀ᶠ n in U, predRange i J (p n) (q n)) → W p = W q := by
  classical
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro p q hp hr
    have e (k) (hk : k ∈ J) := ih (J.erase k) (Finset.erase_ssubset hk)
    let seen := fun k n => ∃ t, p n < t ∧ t ≤ q n ∧ i t = k
    by_cases miss : ∃ k ∈ J, ¬ ∀ᶠ n in U, seen k n
    · obtain ⟨k,hk,hn⟩ := miss
      apply e k hk p q hp
      filter_upwards [hr, (U.eventually_not.mpr hn)] with n h hn
      exact ⟨h.1,fun t h₁ h₂ => Finset.mem_erase.mpr ⟨fun he => hn ⟨t,h₁,h₂,he⟩, h.2 t h₁ h₂⟩⟩
    push_neg at miss
    have both (k) (hk : k ∈ J) : W p ∈ A k ∧ W q ∈ A k := by
      have hs := miss k hk
      let r := fun n => if h : seen k n then (pred_first h).choose else p n
      let t := fun n => if h : seen k n then (pred_last h).choose else p n
      have fr : ∀ᶠ n in U, p n ≤ r n ∧ r n < q n ∧ i (r n + 1) = k ∧ ∀ j, p n < j → j ≤ r n → i j ≠ k := hs.mono fun n h => by simpa [r,h] using (pred_first h).choose_spec
      have lt' : ∀ᶠ n in U, p n < t n ∧ t n ≤ q n ∧ i (t n) = k ∧ ∀ j, t n < j → j ≤ q n → i j ≠ k := hs.mono fun n h => by simpa [t,h] using (pred_last h).choose_spec
      have ht := tendsto_atTop_mono' (l := (U : Filter ℕ)) (lt'.mono fun n h => h.1.le) hp
      have er := e k hk p r hp (by filter_upwards [hr,fr] with n h f; exact ⟨f.1,fun j a b => Finset.mem_erase.mpr ⟨f.2.2.2 j a b,h.2 j a (b.trans f.2.1.le)⟩⟩)
      have et := e k hk t q ht (by filter_upwards [hr,lt'] with n h f; exact ⟨f.2.1,fun j a b => Finset.mem_erase.mpr ⟨f.2.2.2 j a b,h.2 j (f.1.trans a) b⟩⟩)
      rw [er, ← et]
      exact ⟨step r (tendsto_atTop_mono' _ (fr.mono fun n h => h.1) hp) k (fr.mono fun n h => h.2.2.1),hit t ht k (lt'.mono fun n h => h.2.2.1)⟩
    obtain ⟨l,hl,hm⟩ := pred_common hc h0 hi J (fun k hk => (both k hk).2)
    exact pred_eq_of_inner (fejer J p q hp hr _ fun k hk => (both k hk).1) hl (fejer J p q hp hr _ hm)

theorem pred_dist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ} {A : Fin K → Set H} (hc : ∀ k, Convex ℝ (A k)) {i : ℕ → Fin K} {x : ℕ → H} (hx : ∀ n, x (n+1) ∈ A (i (n+1)) ∧ ∀ y ∈ A (i (n+1)), ‖x n - x (n+1)‖ ≤ ‖x n-y‖) {J : Finset (Fin K)} {s t : ℕ} (hr : predRange i J s t) {a : H} (ha : ∀ k ∈ J, a ∈ A k) : ‖x t-a‖^2 ≤ ‖x s-a‖^2 := by
  obtain ⟨st,hr⟩ := hr
  induction t,st using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h := pred_proj (hc _) (hx n).1 (hx n).2 (ha _ (hr _ (by omega) le_rfl))
    have h' := ih fun t ht htn => hr t ht (by omega)
    nlinarith [sq_nonneg ‖x n - x (n+1)‖]

theorem pred_fejer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ} {A : Fin K → Set H} (hc : ∀ k, Convex ℝ (A k)) {i : ℕ → Fin K} {x : ℕ → H} (hx : ∀ n, x (n+1) ∈ A (i (n+1)) ∧ ∀ y ∈ A (i (n+1)), ‖x n - x (n+1)‖ ≤ ‖x n-y‖) {U : Ultrafilter ℕ} {W : (ℕ → ℕ) → H} (hW : ∀ p v, Tendsto (fun n => inner ℝ (x (p n)) v) (U : Filter ℕ) (𝓝 (inner ℝ (W p) v))) {L : ℝ} (hL : Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 L)) (J : Finset (Fin K)) (p q : ℕ → ℕ) (hp : Tendsto p (U : Filter ℕ) atTop) (hr : ∀ᶠ n in U, predRange i J (p n) (q n)) (a : H) (ha : ∀ k ∈ J, a ∈ A k) : inner ℝ (W p) a ≤ inner ℝ (W q) a := by
  have hq := tendsto_atTop_mono' (U : Filter ℕ) (hr.mono fun n h => h.1) hp
  have hh := le_of_tendsto_of_tendsto ((hL.comp hq).sub ((tendsto_const_nhds (x := (2:ℝ))).mul (hW q a))) ((hL.comp hp).sub ((tendsto_const_nhds (x := (2:ℝ))).mul (hW p a))) (by
    filter_upwards [hr] with n h
    have hh := pred_dist hc hx h ha
    rw [norm_sub_sq_real,norm_sub_sq_real] at hh
    dsimp
    linarith)
  linarith

section
open Filter Topology OMA.S_arxiv_2112_05094
open Filter Topology
end

section
open Filter Topology OMA.S_arxiv_2112_05094
open Filter Topology
end

open Filter Topology

theorem pred_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x : ℕ → H} (h : ∀ n, ‖x (n+1)‖^2 + ‖x n-x (n+1)‖^2 ≤ ‖x n‖^2) : (∃ L : ℝ, Tendsto (fun n => ‖x n‖^2) atTop (𝓝 L)) ∧ Tendsto (fun n => ‖x n-x (n+1)‖) atTop (𝓝 0) := by
  have hanti : Antitone (fun n => ‖x n‖^2) := antitone_nat_of_succ_le fun n => by nlinarith [h n,sq_nonneg ‖x n-x (n+1)‖]
  have hl := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n,rfl⟩; positivity⟩
  refine ⟨⟨_,hl⟩,?_⟩
  have hd := hl.sub (hl.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hd
  have ht := squeeze_zero (fun n => sq_nonneg ‖x n-x (n+1)‖) (fun n => by linarith [h n] : ∀ n, ‖x n-x (n+1)‖^2 ≤ ‖x n‖^2 - ‖x (n+1)‖^2) hd
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto _).comp ht

open Filter Topology

theorem pred_step_shift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x : ℕ → H} (hd : Tendsto (fun n => ‖x n-x (n+1)‖) atTop (𝓝 0)) {U : Ultrafilter ℕ} {p : ℕ → ℕ} (hp : Tendsto p (U : Filter ℕ) atTop) {w : H} (hw : ∀ v, Tendsto (fun n => inner ℝ (x (p n)) v) (U : Filter ℕ) (𝓝 (inner ℝ w v))) (v : H) : Tendsto (fun n => inner ℝ (x (p n + 1)) v) (U : Filter ℕ) (𝓝 (inner ℝ w v)) := by
  have hz : Tendsto (fun n => inner ℝ (x (p n)-x (p n+1)) v) (U : Filter ℕ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => abs_real_inner_le_norm _ _)
    simpa using (hd.comp hp).mul_const ‖v‖
  simpa [inner_sub_left] using (hw v).sub hz

theorem pred_scalar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {K : ℕ} {A : Fin K → Set H} (hc : ∀ k, Convex ℝ (A k)) (hs : ∀ k, IsClosed (A k)) (hA : (⋂ k, A k) = {0}) (hi : ∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k) {i : ℕ → Fin K} (hf : ∀ k N, ∃ n ≥ N, i n = k) {x : ℕ → H} (hx : ∀ n, x (n+1) ∈ A (i (n+1)) ∧ ∀ y ∈ A (i (n+1)), ‖x n - x (n+1)‖ ≤ ‖x n-y‖) : ∀ v, Tendsto (fun n => inner ℝ (x n) v) atTop (𝓝 0) := by
  classical
  have h0 := Set.mem_iInter.mp (show (0:H) ∈ ⋂ k, A k by rw [hA]; rfl)
  have hE (n) := pred_proj (hc _) (hx n).1 (hx n).2 (h0 _)
  simp only [sub_zero] at hE
  obtain ⟨⟨L,hL⟩,hd⟩ := pred_limits hE
  have hb : Antitone (fun n => ‖x n‖) := antitone_nat_of_succ_le fun n => by nlinarith [hE n,sq_nonneg ‖x n-x (n+1)‖,norm_nonneg (x n),norm_nonneg (x (n+1))]
  intro v
  apply (Filter.tendsto_iff_ultrafilter ..).mpr
  intro U hU
  choose W hW using fun p : ℕ → ℕ => weakUltraExists U (x ∘ p) ‖x 0‖ (fun n => hb (Nat.zero_le _))
  have hit0 (p : ℕ → ℕ) (hp : Tendsto p (U : Filter ℕ) atTop) (k) (hh : ∀ᶠ n in U, i (p n) = k) : W p ∈ A k := by
    apply weakMemClosedConvex (hc k) (hs k) _ (hW p)
    filter_upwards [hh,hp.eventually (eventually_ge_atTop 1)] with n he hn
    dsimp [Function.comp_def]
    rw [← he]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p n ≠ 0)
    rw [hj]; exact (hx j).1
  have step0 (p : ℕ → ℕ) (hp : Tendsto p (U : Filter ℕ) atTop) (k) (hh : ∀ᶠ n in U, i (p n+1) = k) : W p ∈ A k := by
    apply weakMemClosedConvex (hc k) (hs k) _ (pred_step_shift hd hp (hW p))
    filter_upwards [hh] with n he
    rw [← he]; exact (hx _).1
  have he := pred_interval hc h0 hi U i W hit0 step0 (pred_fejer hc hx hW hL)
  have hz : W id = 0 := by
    apply singleton_intersection_zero hA
    intro k
    choose q hq1 hq2 using hf k
    have eq := he Finset.univ id q hU (Eventually.of_forall fun n => ⟨hq1 n,fun _ _ _ => Finset.mem_univ _⟩)
    rw [eq]; exact hit0 q (tendsto_atTop_mono' _ (Eventually.of_forall hq1) (show Tendsto id (U : Filter ℕ) atTop from hU)) k (Eventually.of_forall hq2)
  simpa [hz] using hW id v

section
open Filter Topology OMA.S_arxiv_2112_05094
open Filter Topology
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_05094.main := by
  intro H _ _ _ K hK A hs hc hA i hf x hx
  constructor
  · intro hi
    exact weakSingletonOfScalars x (pred_scalar hc hs hA hi hf hx)
  · intro hS
    exact pred_scalar hc hs hA (fun k => submoduleInternal (hS k)) hf hx
