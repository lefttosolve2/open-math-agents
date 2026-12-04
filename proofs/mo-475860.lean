import OMAStatements.S_mo_475860
open OMA.S_mo_475860
open MeasureTheory ProbabilityTheory Set Filter
open WindowBlocks WindowTransfer WindowExamples WindowWitness
open scoped ENNReal BigOperators

namespace ExitProof

variable {Ω : Type*} [MeasurableSpace Ω]

lemma mvec {ι : Type*} (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (f : ι → ℕ) :
    Measurable (fun w i => X (f i) w) :=
  measurable_pi_lambda _ fun i => hm _

lemma law {ι : Type*} [Fintype ι] (P : Measure Ω) (ν : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, P.map (X i) = ν) (f : ι → ℕ) (hf : Function.Injective f) :
    MeasurePreserving (fun w i => X (f i) w) P (Measure.pi fun _ : ι => ν) := by
  refine ⟨mvec X hm f, ?_⟩
  rw [iIndepFun.map_fun_eq_pi_map (fun i => (hm (f i)).aemeasurable) (hi.precomp hf)]
  simp [hd]

lemma indepVec {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (f : ι → ℕ) (g : κ → ℕ) (hd : ∀ i j, f i ≠ g j) :
    IndepFun (fun w i => X (f i) w) (fun w j => X (g j) w) P := by
  classical
  let S := Finset.univ.image f
  let T := Finset.univ.image g
  have hf (i : ι) : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have hg (j : κ) : g j ∈ T := Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hST : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hk'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk'
    exact hd i j hj.symm
  exact (hi.indepFun_finset S T hST hm).comp
    (measurable_pi_lambda _ fun i => measurable_pi_apply ⟨f i, hf i⟩)
    (measurable_pi_lambda _ fun j => measurable_pi_apply ⟨g j, hg j⟩)

lemma allowedM (N : ℕ) (a b : ℝ) : MeasurableSet (allowed N a b) :=
  measurableSet_Ioo.preimage (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

lemma goodM {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (N : ℕ) (a b : ℝ) (k : ℕ) :
    MeasurableSet (good X N a b k) :=
  (allowedM N a b).preimage (mvec X hm _)

lemma survM {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (N : ℕ) (a b : ℝ) (t : ℕ) :
    MeasurableSet (survive X N a b t) := by
  have h : survive X N a b t = ⋂ i : Fin t, good X N a b i := by
    ext w
    simp [survive]
    exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩
  rw [h]
  exact MeasurableSet.iInter fun i => goodM hm N a b i

lemma exitM {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (N : ℕ) (a b : ℝ) :
    Measurable (exitTime X N a b) :=
  Measurable.ennreal_tsum fun i => measurable_const.indicator (survM hm N a b (i+1))

lemma measureGood (P : Measure Ω) (ν : Measure ℝ) {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hd : ∀ i, P.map (X i) = ν)
    (N : ℕ) (a b : ℝ) (k : ℕ) : P (good X N a b k) = single ν N a b := by
  have h := law P ν X hm hi hd (fun i : Fin N => k + i.val) (by intro i j e; exact Fin.ext (Nat.add_left_cancel e))
  change P (_ ⁻¹' allowed N a b) = (Measure.pi fun _ : Fin N => ν) (allowed N a b)
  rw [← h.map_eq, Measure.map_apply h.measurable (allowedM N a b)]
  rfl

lemma exitIntegral (P : Measure Ω) {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (N : ℕ) (a b : ℝ) :
    (∫⁻ w, exitTime X N a b w ∂P) = ∑' t, P (survive X N a b (t+1)) := by
  unfold exitTime
  rw [lintegral_tsum]
  · congr 1
    funext t
    rw [lintegral_indicator (survM hm N a b _)]
    simp
  · intro t
    exact (measurable_const.indicator (survM hm N a b _)).aemeasurable

end ExitProof

namespace ExitProof

variable {Ω : Type*} [MeasurableSpace Ω]

open Classical in
noncomputable def run (n : ℕ) (a b : ℝ) :
    (t : ℕ) → History n → (Fin t → ℝ) → ℝ≥0∞
  | 0, _, _ => 1
  | t+1, h, z => if pass a b h (z 0) then
      run n a b t (advance h (z 0)) (fun i => z i.succ) else 0

lemma mAdvance {n : ℕ} : Measurable (fun p : History n × ℝ => advance p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i.val+1<n
  · simpa [advance, hi, Function.comp_def] using (measurable_pi_apply (⟨i.val+1,hi⟩ : Fin n)).comp measurable_fst
  · simpa [advance, hi] using (measurable_snd : Measurable (Prod.snd : History n × ℝ → ℝ))

lemma mPass {n : ℕ} (a b : ℝ) :
    MeasurableSet {p : History n × ℝ | pass a b p.1 p.2} :=
  measurableSet_Ioo.preimage
    ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst).add measurable_snd)

lemma runM (n : ℕ) (a b : ℝ) (t : ℕ) :
    Measurable (fun p : History n × (Fin t → ℝ) => run n a b t p.1 p.2) := by
  classical
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hz : Measurable (fun p : History n × (Fin (t+1) → ℝ) => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have hh := measurable_fst.prodMk hz
    have hp : MeasurableSet {p : History n × (Fin (t+1) → ℝ) | pass a b p.1 (p.2 0)} :=
      (mPass a b).preimage hh
    simp only [run]
    exact (ih.comp ((mAdvance.comp hh).prodMk (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i.succ).comp measurable_snd))).ite hp (measurable_const (a := (0 : ℝ≥0∞)))

lemma transferRun (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (a b : ℝ) (t : ℕ)
    (h : History n) :
    (∫⁻ z, run n a b t h z ∂(Measure.pi fun _ : Fin t => ν)) =
      (step (n:=n) ν a b)^[t] (fun _ => 1) h := by
  classical
  induction t generalizing h with
  | zero => simp [run]
  | succ t ih =>
    let F : ℝ × (Fin t → ℝ) → ℝ≥0∞ := fun p => if pass a b h p.1 then
      run n a b t (advance h p.1) p.2 else 0
    have hh : Measurable (fun p : ℝ × (Fin t → ℝ) => (h, p.1)) :=
      measurable_const.prodMk measurable_fst
    have hF : Measurable F := by
      have hp : MeasurableSet {p : ℝ × (Fin t → ℝ) | pass a b h p.1} :=
        (mPass a b).preimage hh
      exact ((runM n a b t).comp
        ((mAdvance.comp hh).prodMk measurable_snd)).ite hp (measurable_const (a := (0 : ℝ≥0∞)))
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (t+1) => ν) (0 : Fin (t+1))
    have he := mp.lintegral_comp hF
    change (∫⁻ z, F (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 z)
      ∂(Measure.pi fun _ : Fin (t+1) => ν)) = _ at he
    have hz (z : Fin (t+1) → ℝ) :
        F (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 z) = run n a b (t+1) h z := by
      change (if pass a b h (z 0) then run n a b t (advance h (z 0))
        (fun i => z (Fin.succAbove 0 i)) else 0) = _
      simp [run, Fin.zero_succAbove]
    simp_rw [hz] at he
    rw [he, lintegral_prod F hF.aemeasurable, Function.iterate_succ_apply']
    conv_rhs => rw [step]
    apply lintegral_congr
    intro x
    by_cases hx : pass a b h x <;> simp [F, hx, ih]

open Classical in
lemma runPath (X : ℕ → Ω → ℝ) (n : ℕ) (a b : ℝ) (t k : ℕ) (w : Ω) :
    run n a b t (slice X n k w) (slice X t (k+n) w) =
      if ∀ j < t, w ∈ good X (n+1) a b (k+j) then 1 else 0 := by
  classical
  induction t generalizing k with
  | zero => simp [run]
  | succ t ih =>
    have hp : pass a b (slice X n k w) (slice X (t+1) (k+n) w 0) ↔
        w ∈ good X (n+1) a b k := by
      change ((∑ i : Fin n, X (k+i.val) w) + X (k+n+0) w ∈ Ioo a b) ↔
        (∑ i : Fin (n+1), X (k+i.val) w) ∈ Ioo a b
      rw [Fin.sum_univ_castSucc]
      rfl
    have ha : advance (slice X n k w) (slice X (t+1) (k+n) w 0) = slice X n (k+1) w := by
      funext i
      unfold advance
      split <;> rename_i hh
      · change X (k+(i.val+1)) w = X (k+1+i.val) w
        exact congrArg (fun l => X l w) (by omega)
      · change X (k+n+0) w = X (k+1+i.val) w
        exact congrArg (fun l => X l w) (by have := i.isLt; omega)
    have hs : (fun i : Fin t => slice X (t+1) (k+n) w i.succ) =
        slice X t (k+1+n) w := by
      funext i
      change X (k+n+(i.val+1)) w = X (k+1+n+i.val) w
      exact congrArg (fun l => X l w) (by omega)
    rw [run, hp, ha, hs, ih]
    have he : (∀ j < t+1, w ∈ good X (n+1) a b (k+j)) ↔
        w ∈ good X (n+1) a b k ∧ ∀ j < t, w ∈ good X (n+1) a b (k+1+j) := by
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
        convert h (j+1) (by omega) using 2 <;> omega
      · rintro ⟨h0, hh⟩ j hj
        cases j with
        | zero => simpa using h0
        | succ j =>
          convert hh j (by omega) using 2 <;> omega
    simp only [he]
    split <;> simp_all

lemma transferLaw (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (X : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hd : ∀ i, P.map (X i) = ν)
    (n : ℕ) (a b : ℝ) (t : ℕ) :
    P (survive X (n+1) a b t) =
      ∫⁻ h, (step (n:=n) ν a b)^[t] (fun _ => 1) h ∂(Measure.pi fun _ : Fin n => ν) := by
  classical
  let f : Fin n → ℕ := fun i => i.val
  let g : Fin t → ℕ := fun i => n+i.val
  have hf := law P ν X hm hi hd f Fin.val_injective
  have hg := law P ν X hm hi hd g (fun i j e => Fin.ext (Nat.add_left_cancel e))
  have hind := indepVec hm hi f g (by intro i j; have := i.isLt; dsimp [f,g]; omega)
  have hp : MeasurePreserving (fun w => (slice X n 0 w, slice X t n w)) P
      ((Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin t => ν)) := by
    have hh := IndepFun.map_prod_eq_prod_map_map hf.measurable.aemeasurable hg.measurable.aemeasurable hind
    rw [hf.map_eq, hg.map_eq] at hh
    have e : (fun w => (slice X n 0 w, slice X t n w)) =
        (fun w => ((fun i => X (f i) w), (fun j => X (g j) w))) := by
      funext w
      apply Prod.ext <;> funext i <;> simp [slice, f, g]
    rw [e]
    exact ⟨hf.measurable.prodMk hg.measurable, hh⟩
  simp_rw [← transferRun ν n a b t]
  rw [← lintegral_prod _ (runM n a b t).aemeasurable]
  · rw [← hp.lintegral_comp (runM n a b t)]
    have he : (fun w => run n a b t (slice X n 0 w) (slice X t n w)) =
        (survive X (n+1) a b t).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext w
      have he := runPath X n a b t 0 w
      simp only [Nat.zero_add] at he
      rw [he]
      by_cases hw : w ∈ survive X (n+1) a b t
      · exact (if_pos (show ∀ j < t, w ∈ good X (n+1) a b j from hw)).trans
          (Set.indicator_of_mem hw (fun _ => (1 : ℝ≥0∞))).symm
      · exact (if_neg (show ¬ ∀ j < t, w ∈ good X (n+1) a b j from hw)).trans
          (Set.indicator_of_notMem hw (fun _ => (1 : ℝ≥0∞))).symm
    rw [he, lintegral_indicator (survM hm _ _ _ _)]
    simp

end ExitProof

namespace ExitProof

variable {Ω : Type*} [MeasurableSpace Ω]

def blocks (X : ℕ → Ω → ℝ) (N : ℕ) (a b : ℝ) (m : ℕ) : Set Ω :=
  ⋂ j : Fin m, good X N a b (j.val*N)

lemma blockMeasure (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, P.map (X i) = ν) (N : ℕ) (a b : ℝ) (m : ℕ) :
    P (blocks X N a b m) = (single ν N a b)^m := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    let f : Fin (m*N) → ℕ := fun i => i.val
    let g : Fin N → ℕ := fun i => m*N+i.val
    let A : Set (Fin (m*N) → ℝ) := ⋂ j : Fin m,
      (fun (z : Fin (m*N) → ℝ) (i : Fin N) => z ⟨j.val*N+i.val, by
        have h := Nat.mul_le_mul_right N (show j.val+1 ≤ m from j.isLt)
        rw [Nat.add_mul, one_mul] at h
        have := i.isLt
        omega⟩) ⁻¹' allowed N a b
    have hA : MeasurableSet A := MeasurableSet.iInter fun _ =>
      (allowedM N a b).preimage (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    have hpre : (fun w i => X (f i) w) ⁻¹' A = blocks X N a b m := by
      ext w
      simp only [A, blocks, mem_preimage, mem_iInter]
      rfl
    have hnext : (fun w i => X (g i) w) ⁻¹' allowed N a b = good X N a b (m*N) := rfl
    have hsplit : blocks X N a b (m+1) = blocks X N a b m ∩ good X N a b (m*N) := by
      ext w
      simp only [blocks, mem_iInter, mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun i => h i.castSucc, h (Fin.last m)⟩
      · rintro ⟨h, hl⟩ i
        exact Fin.lastCases hl (fun j => h j) i
    have hin := indepVec hm hi f g (by intro i j; have := i.isLt; dsimp [f,g]; omega)
    have hf := mvec X hm f
    have hg := mvec X hm g
    have hh := IndepFun.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable hin
    have hh' := congrArg (fun μ : Measure ((Fin (m*N) → ℝ) × (Fin N → ℝ)) =>
      μ (A ×ˢ allowed N a b)) hh
    rw [Measure.map_apply (hf.prodMk hg) (hA.prod (allowedM N a b)), Measure.prod_prod,
      Measure.map_apply hf hA, Measure.map_apply hg (allowedM N a b), hpre, hnext] at hh'
    have hpp : (fun w => ((fun i => X (f i) w), (fun i => X (g i) w))) ⁻¹'
        (A ×ˢ allowed N a b) = blocks X N a b m ∩ good X N a b (m*N) := by
      rw [← hpre, ← hnext]
      rfl
    rw [hpp] at hh'
    rw [hsplit, hh', ih, measureGood P ν hm hi hd, pow_succ]

lemma bound (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, P.map (X i) = ν) (N : ℕ) (hN : 0 < N) (a b : ℝ) (t : ℕ) :
    P (survive X N a b t) ≤ (single ν N a b)^(t ⌈/⌉ N) := by
  rw [← blockMeasure P ν X hm hi hd]
  apply measure_mono
  intro w hw
  change ∀ k < t, w ∈ good X N a b k at hw
  refine mem_iInter.mpr fun j => hw _ ?_
  have hj : j.val < (t+N-1)/N := by simpa only [← Nat.ceilDiv_eq_add_pred_div] using j.isLt
  have he := (Nat.lt_div_iff_mul_lt hN).mp hj
  omega

end ExitProof

namespace ExitProof

variable {Ω : Type*} [MeasurableSpace Ω]

lemma certain (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, P.map (X i) = ν) (N : ℕ) (a b : ℝ) (hq : single ν N a b = 1) :
    ∀ᵐ w ∂P, exitTime X N a b w = ∞ := by
  have ha : ∀ k, ∀ᵐ w ∂P, w ∈ good X N a b k := by
    intro k
    rw [ae_iff]
    change P (good X N a b k)ᶜ = 0
    rw [measure_compl (goodM hm N a b k) (measure_ne_top P _), measureGood P ν hm hi hd, hq]
    simp
  filter_upwards [ae_all_iff.mpr ha] with w hw
  have hs (k : ℕ) : w ∈ survive X N a b (k+1) := fun j _ => hw j
  simp only [exitTime, Set.indicator_of_mem (hs _), Pi.one_apply]
  simpa using ENNReal.tsum_geometric 1

def divBlocks (N : ℕ) (hN : 0 < N) : (ℕ × Fin N) ≃ ℕ where
  toFun p := N*p.1+p.2.val
  invFun k := (k/N, ⟨k%N, Nat.mod_lt _ hN⟩)
  left_inv := by
    rintro ⟨j,i⟩
    apply Prod.ext
    · change (N*j+i.val)/N = j
      simp [Nat.mul_add_div hN, Nat.div_eq_of_lt i.isLt]
    · apply Fin.ext
      change (N*j+i.val)%N = i.val
      simp [Nat.mod_eq_of_lt i.isLt]
  right_inv k := Nat.div_add_mod k N

lemma tailSeries (q : ℝ≥0∞) (N : ℕ) (hN : 0 < N) (L : ℕ) :
    (∑' t : ℕ, q^((t+L*N+1) ⌈/⌉ N)) = N*q^(L+1)/(1-q) := by
  rw [← (divBlocks N hN).tsum_eq]
  change (∑' c : ℕ × Fin N, q^((N*c.1+c.2.val+L*N+1) ⌈/⌉ N)) = _
  rw [ENNReal.tsum_prod (f := fun j (i : Fin N) => q^((N*j+i.val+L*N+1) ⌈/⌉ N))]
  have he (j : ℕ) (i : Fin N) : ((N*j+i.val+L*N+1) ⌈/⌉ N) = L+1+j := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have h : N*j+i.val+L*N+1+N-1 = N*(L+1+j)+i.val := by
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm L N]
      omega
    rw [h, Nat.mul_add_div hN, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  simp only [he, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add, ← mul_assoc, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric, div_eq_mul_inv]

lemma estimate (P : Measure Ω) (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (N : ℕ) (hN : 0 < N) (a b : ℝ) (q : ℝ≥0∞)
    (hb : ∀ t, P (survive X N a b t) ≤ q^(t ⌈/⌉ N)) (L : ℕ) :
    let partialSum := ∑ t ∈ Finset.range (L*N), P (survive X N a b (t+1))
    partialSum ≤ (∫⁻ w, exitTime X N a b w ∂P) ∧
    (∫⁻ w, exitTime X N a b w ∂P) ≤ partialSum + N*q^(L+1)/(1-q) := by
  dsimp only
  rw [exitIntegral P hm]
  let f : ℕ → ℝ≥0∞ := fun t => P (survive X N a b (t+1))
  refine ⟨?_, ?_⟩
  · rw [ENNReal.tsum_eq_iSup_nat]
    exact le_iSup (fun k => ∑ t ∈ Finset.range k, f t) (L*N)
  · have hh : (∑' t, f (t+L*N)) ≤ N*q^(L+1)/(1-q) := by
      rw [← tailSeries q N hN L]
      exact ENNReal.tsum_le_tsum fun t => hb _
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro k
    calc
      (∑ t ∈ Finset.range k, f t) ≤ ∑ t ∈ Finset.range (L*N+k), f t :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left k (L*N)))
      _ = (∑ t ∈ Finset.range (L*N), f t) + ∑ t ∈ Finset.range k, f (t+L*N) := by
        rw [Finset.sum_range_add]
        simp [Nat.add_comm]
      _ ≤ _ := add_le_add le_rfl (le_trans (by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact le_iSup (fun k => ∑ t ∈ Finset.range k, f (t+L*N)) k) hh)

lemma finiteIntegral (P : Measure Ω) (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (N : ℕ) (hN : 0 < N) (a b : ℝ) (q : ℝ≥0∞)
    (hb : ∀ t, P (survive X N a b t) ≤ q^(t ⌈/⌉ N)) (hq : q < 1) :
    (∫⁻ w, exitTime X N a b w ∂P) < ∞ := by
  have h := (estimate P X hm N hN a b q hb 0).2
  simp at h
  refine h.trans_lt (ENNReal.div_lt_top ?_ ?_)
  · exact (ENNReal.mul_lt_top (by simp) (hq.trans (by simp))).ne
  · exact fun hz => hq.not_ge (tsub_eq_zero_iff_le.mp hz)

end ExitProof

namespace ExitProof

lemma atomProb (p h : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) :
    IsProbabilityMeasure (threeAtom p h) := by
  constructor
  simp only [threeAtom, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add (add_nonneg hp hp) hr]
  norm_num [show p+p+(1-2*p)=1 by ring]

lemma atomInt (p h : ℝ) (f : ℝ → ℝ) (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) :
    (∫ x, f x ∂threeAtom p h) = p * f h + p * f (-h) + (1-2*p)*f 0 := by
  have H (c a : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac a) :=
    (integrable_dirac (by simp : ‖f a‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top
  unfold threeAtom
  rw [integral_add_measure ((H p h).add_measure (H p (-h))) (H (1-2*p) 0),
    integral_add_measure (H p h) (H p (-h))]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hr, smul_eq_mul]

lemma atomMean (p h : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) :
    (∫ x : ℝ, x ∂threeAtom p h) = 0 := by
  rw [atomInt p h (fun x => x) hp hr]
  ring

lemma atomVar (p h : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) :
    variance (fun x : ℝ => x) (threeAtom p h) = 2*p*h^2 := by
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) (threeAtom p h) from measurable_id.aemeasurable), atomMean p h hp hr,
    atomInt p h (fun x => (x-0)^2) hp hr]
  ring

lemma iidM (i : ℕ) : Measurable (coordinate i) := measurable_pi_apply i

lemma iidI (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun coordinate (iid ν) :=
  iIndepFun_infinitePi (X := fun _ : ℕ => fun x : ℝ => x) (fun _ => measurable_id)

lemma iidD (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ℕ) :
    (iid ν).map (coordinate i) = ν :=
  Measure.infinitePi_map_eval (fun _ : ℕ => ν) i

lemma smallExit [IsProbabilityMeasure small] (N : ℕ) :
    ∀ᵐ w ∂iid small, tau N w = ∞ := by
  have hs : small (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    simp [threeAtom, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator]
  have hae : ∀ i, ∀ᵐ w ∂iid small, coordinate i w ∈ Icc (-1 : ℝ) 1 := by
    intro i
    rw [ae_iff]
    change iid small (coordinate i ⁻¹' (Icc (-1 : ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply (iidM i) measurableSet_Icc.compl, iidD, hs]
  filter_upwards [ae_all_iff.mpr hae] with w hw
  have hg (k : ℕ) : w ∈ good coordinate N (lower N) (upper N) k := by
    change lower N < (∑ i : Fin N, coordinate (k+i.val) w) ∧
      (∑ i : Fin N, coordinate (k+i.val) w) < upper N
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin N) _ => (hw (k+i.val)).1)
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin N) _ => (hw (k+i.val)).2)
    simp at hl hu
    unfold lower upper
    constructor <;> linarith
  have hsurv (k : ℕ) : w ∈ survive coordinate N (lower N) (upper N) (k+1) := fun j _ => hg j
  simp only [tau, exitTime, Set.indicator_of_mem (hsurv _), Pi.one_apply]
  simpa using ENNReal.tsum_geometric 1

lemma largeBad [IsProbabilityMeasure large] (N : ℕ) (hN : 0 < N) :
    (ENNReal.ofReal (1/16))^N ≤ iid large (good coordinate N (lower N) (upper N) 0)ᶜ := by
  let A : Set (Fin N → ℝ) := univ.pi (fun _ => ({2} : Set ℝ))
  have hA : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_singleton _)
  have hl := law (iid large) large coordinate iidM (iidI large) (iidD large)
    (fun i : Fin N => i.val) Fin.val_injective
  have hp : iid large ((fun w (i : Fin N) => coordinate i.val w) ⁻¹' A) =
      (ENNReal.ofReal (1/16))^N := by
    rw [← Measure.map_apply hl.measurable hA, hl.map_eq]
    change (Measure.pi fun _ : Fin N => large) (univ.pi (fun _ => ({2} : Set ℝ))) = _
    rw [Measure.pi_pi]
    have h2 : large ({2} : Set ℝ) = ENNReal.ofReal (1/16) := by
      norm_num [threeAtom, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator]
    simp [h2]
  rw [← hp]
  apply measure_mono
  intro w hw
  have he (i : Fin N) : coordinate i.val w = 2 := by
    have := (Set.mem_pi.mp hw) i (Set.mem_univ i)
    exact this
  change ¬ (lower N < (∑ i : Fin N, coordinate (0+i.val) w) ∧
    (∑ i : Fin N, coordinate (0+i.val) w) < upper N)
  simp only [Nat.zero_add, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hh : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold upper
  intro ht
  have := ht.2
  linarith

end ExitProof

namespace ExitProof

variable {Ω : Type*} [MeasurableSpace Ω]

lemma winFin (X : ℕ → Ω → ℝ) (N k : ℕ) (w : Ω) :
    win X N k w = ∑ i : Fin N, X (k+i.val) w := by
  rw [win, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact (Fin.sum_univ_eq_sum_range (fun j => X (k+j) w) N).symm

lemma noMart (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, MemLp (X i) 2 P)
    (hv : 0 < variance (X 0) P) (N : ℕ) (hN : 1 < N) (mean : ℝ)
    (h : ∀ k, StronglyMeasurable (win X N k)) :
    ¬ Martingale (scaled X N mean) (Filtration.natural (win X N) h) P := by
  classical
  intro H
  let f : Ω → ℝ := scaled X N mean N
  let g : Ω → (Set.Iic (0 : ℕ) → ℝ) := fun w j => win X N j.val w
  have hf : Measurable f := ((h N).measurable.mul_const _).sub_const _
  have hind : IndepFun f g P := by
    have hh := indepVec hm hi (fun i : Fin N => N+i.val) (fun i : Fin N => i.val)
      (by intro i j; have := j.isLt; omega)
    let F : (Fin N → ℝ) → ℝ := fun z => (∑ i, z i) * ((N:ℝ)/(N-1))^N -
      mean * ∑ j ∈ Finset.range N, ((N:ℝ)/(N-1))^(j+1)
    let G : (Fin N → ℝ) → (Set.Iic (0 : ℕ) → ℝ) := fun z _ => ∑ i, z i
    have hsum : Measurable (fun z : Fin N → ℝ => ∑ i, z i) :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have hh' := hh.comp ((hsum.mul_const _).sub_const _ : Measurable F)
      (measurable_pi_lambda G (fun _ => hsum))
    have ef : F ∘ (fun w (i : Fin N) => X (N+i.val) w) = f := by
      funext w
      simp only [Function.comp_apply, F, f, scaled, winFin]
    have eg : G ∘ (fun w (i : Fin N) => X i.val w) = g := by
      funext w j
      have hj : j.val = 0 := Nat.eq_zero_of_le_zero j.property
      simp [Function.comp_apply, G, g, hj, winFin]
    rwa [ef, eg] at hh'
  let m₁ := MeasurableSpace.comap f (inferInstance : MeasurableSpace ℝ)
  let ℱ := Filtration.natural (win X N) h
  have hin : Indep m₁ (ℱ 0) P := by
    rw [Filtration.natural_eq_comap]
    exact hind
  have hfm : @StronglyMeasurable Ω ℝ _ m₁ f :=
    (Measurable.of_comap_le (show MeasurableSpace.comap f _ ≤ m₁ from le_rfl)).stronglyMeasurable
  have hc := condExp_indep_eq hf.comap_le (ℱ.le 0) hfm hin
  have ha := H.condExp_ae_eq (show 0 ≤ N by omega)
  have he : win X N 0 =ᵐ[P] fun _ => ∫ w, f w ∂P := by
    have h0 : scaled X N mean 0 = win X N 0 := by
      funext w
      simp [scaled]
    rw [← h0]
    exact ha.symm.trans hc
  have hvzero : variance (win X N 0) P = 0 := by
    rw [variance_congr he, variance_eq_integral measurable_const.aemeasurable]
    simp
  let Y : Fin N → Ω → ℝ := fun i => X i.val
  have hy : win X N 0 = ∑ i, Y i := by
    funext w
    simp [winFin, Finset.sum_apply, Y]
  rw [hy, variance_sum (show ∀ i : Fin N, MemLp (Y i) 2 P from fun i => hl i.val)] at hvzero
  have hdiag (i : Fin N) : (∑ j, covariance (Y i) (Y j) P) = variance (Y i) P := by
    rw [Finset.sum_eq_single i, covariance_self (hm i.val).aemeasurable]
    · intro j _ hj
      exact (hi.indepFun (fun e => hj (Fin.ext e).symm)).covariance_eq_zero (hl _) (hl _)
    · simp
  simp_rw [hdiag] at hvzero
  let i : Fin N := ⟨0, by omega⟩
  have hh : variance (Y i) P ≤ ∑ j, variance (Y j) P :=
    Finset.single_le_sum (f := fun j => variance (Y j) P) (fun j _ => variance_nonneg (Y j) P) (Finset.mem_univ i)
  exact hv.not_ge (hvzero ▸ hh)

end ExitProof

open ExitProof

theorem OMA.solution : type_of% @OMA.S_mo_475860.main := by
  classical
  refine ⟨?_, ?_, fun _ _ => noMart⟩
  · intro Ω _ P _ ν _ X hm hi hd n a b
    dsimp only
    have hb := bound P ν X hm hi hd (n+1) (by omega) a b
    refine ⟨transferLaw P ν X hm hi hd n a b, hb, exitIntegral P hm (n+1) a b,
      ?_, finiteIntegral P X hm (n+1) (by omega) a b _ hb,
      estimate P X hm (n+1) (by omega) a b _ hb⟩
    intro hq
    simpa using lintegral_congr_ae (certain P ν X hm hi hd (n+1) a b hq)
  · letI : IsProbabilityMeasure small := atomProb (1/4) 1 (by norm_num) (by norm_num)
    letI : IsProbabilityMeasure large := atomProb (1/16) 2 (by norm_num) (by norm_num)
    letI : IsProbabilityMeasure (iid small) := by unfold iid; infer_instance
    letI : IsProbabilityMeasure (iid large) := by unfold iid; infer_instance
    refine ⟨⟨small, inferInstance⟩, ⟨large, inferInstance⟩, rfl, rfl, ?_⟩
    intro N hN
    change (∫ x, x ∂small) = (∫ x, x ∂large) ∧
      variance (fun x : ℝ => x) small = variance (fun x : ℝ => x) large ∧
      (∀ᵐ w ∂iid small, tau N w = ∞) ∧ (∀ᵐ w ∂iid large, tau N w < ∞) ∧
      (∫⁻ w, tau N w ∂iid small) = ∞ ∧ (∫⁻ w, tau N w ∂iid large) < ∞ ∧ _
    have hb := largeBad N hN
    have hq : single large N (lower N) (upper N) < 1 := by
      have hm := measureGood (iid large) large iidM (iidI large) (iidD large) N (lower N) (upper N) 0
      rw [measure_compl (goodM iidM N (lower N) (upper N) 0) (measure_ne_top _ _),
        hm, measure_univ] at hb
      by_contra! hle
      rw [tsub_eq_zero_iff_le.mpr hle] at hb
      exact (not_le_of_gt (pos_iff_ne_zero.mpr (pow_ne_zero N (by simp)))) hb
    have hfin : (∫⁻ w, tau N w ∂iid large) < ∞ :=
      finiteIntegral (iid large) coordinate iidM N hN _ _ _
        (bound (iid large) large coordinate iidM (iidI large) (iidD large) N hN _ _) hq
    have hs := smallExit N
    refine ⟨?_, ?_, hs, ae_lt_top (exitM iidM N _ _) hfin.ne, ?_, hfin, largeBad N hN⟩
    · rw [atomMean (1/4) 1 (by norm_num) (by norm_num),
        atomMean (1/16) 2 (by norm_num) (by norm_num)]
    · rw [atomVar (1/4) 1 (by norm_num) (by norm_num),
        atomVar (1/16) 2 (by norm_num) (by norm_num)]
      norm_num
    · simpa using lintegral_congr_ae hs
