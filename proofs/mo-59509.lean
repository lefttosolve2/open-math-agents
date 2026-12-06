import OMAStatements.S_mo_59509
import Mathlib
open Set OMA.S_mo_59509
noncomputable section
private def spike (a : ℝ) (z : (univ : Set ℝ)) : ℚ := if z.val = a then 1 else 0
 private theorem outsideSpike {I : Type} {S : I → Set ℝ}
  (e : ∀ U : Set ℝ, IsOpen U → (U → ℚ) ≃ sections S U)
  (hz : ∀ U h x i, (e U h (fun _ => 0)).val x i = 0)
  (hn : ∀ (U V : Set ℝ) h k (a : V ⊆ U) (f : U → ℚ) (x : V) i,
      (e V k (fun z => f ⟨z.val,a z.property⟩)).val x i = (e U h f).val x i)
  (a y : ℝ) (hy : y ≠ a) (i : I) : (e univ isOpen_univ (spike a)).val y i = 0 := by
  let V : Set ℝ := {a}ᶜ
  have k : IsOpen V := isClosed_singleton.isOpen_compl
  have H := hn univ V isOpen_univ k (subset_univ _) (spike a) ⟨y,hy⟩ i
  have he : (fun z : V => spike a ⟨z.val,mem_univ _⟩) = fun _ => 0 := by
    funext z
    exact if_neg z.property
  rw [he] at H
  exact H.symm.trans (hz V k y i)
theorem OMA.solution : type_of% @OMA.S_mo_59509.main := by
  classical
  rintro ⟨I,S,hS,e,hz,ha,hn⟩
  have nz (a : ℝ) : ∃ i, (e univ isOpen_univ (spike a)).val a i ≠ 0 := by
    by_contra! h
    have eqn : e univ isOpen_univ (spike a) = e univ isOpen_univ (fun _ => 0) := by
      apply Subtype.ext
      funext y i
      rw [hz]
      by_cases hy : y = a
      · simpa [hy] using h i
      · exact outsideSpike e hz hn a y hy i
    have := congrFun ((e univ isOpen_univ).injective eqn) ⟨a,mem_univ _⟩
    simp [spike] at this
  -- Every point forces its own singleton summand. Pull back a section with
  -- germs nonzero on all these coordinates by using disjoint open patches
  -- accumulating at zero, on each of which a singleton spike is prescribed.
  choose j hj using nz
  have singletonSupport (a : ℝ) : S (j a) ⊆ {a} := by
    let F := (e univ isOpen_univ (spike a))
    have G := F.property.2.1 (j a)
    have A : a ∈ S (j a) := by
      by_contra h
      exact hj a (G.1 a trivial h)
    obtain ⟨V,hV,haV,hconst⟩ := G.2.1 a ⟨trivial,A⟩
    obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hV a haV
    intro b hb
    by_contra hne
    have hba : b ≠ a := hne
    let t := min (d/2) (|b-a|/2)
    have ht : 0 < t := lt_min (by linarith) (by have := abs_pos.mpr (sub_ne_zero.mpr hba); linarith)
    have htd : t ≤ d/2 := min_le_left _ _
    have htb : t ≤ |b-a|/2 := min_le_right _ _
    rcases lt_or_gt_of_ne hba with h|h
    · rw [abs_of_neg (sub_neg.mpr h)] at htb
      have hy := (hS _).out hb A (show a-t ∈ Icc b a from ⟨by linarith,by linarith⟩)
      have hv := hball (show a-t ∈ Metric.ball a d by rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (by linarith : a-t-a < 0)]; linarith)
      exact hj a ((hconst _ ⟨⟨hv,trivial⟩,hy⟩).symm.trans (outsideSpike e hz hn a _ (by linarith) _))
    · rw [abs_of_pos (sub_pos.mpr h)] at htb
      have hy := (hS _).out A hb (show a+t ∈ Icc a b from ⟨by linarith,by linarith⟩)
      have hv := hball (show a+t ∈ Metric.ball a d by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < a+t-a)]; linarith)
      exact hj a ((hconst _ ⟨⟨hv,trivial⟩,hy⟩).symm.trans (outsideSpike e hz hn a _ (by linarith) _))
  let p (n : ℕ) : ℝ := (1/2 : ℝ)^n
  let W (n : ℕ) := Ioo (p n * (3/4)) (p n * (5/4))
  have pos (n : ℕ) : 0 < p n := by dsimp [p]; positivity
  have memW (n : ℕ) : p n ∈ W n := ⟨by linarith [pos n],by linarith [pos n]⟩
  have sep {m n : ℕ} (h : m < n) : p n * (5/4) < p m * (3/4) := by
    have H : p n ≤ p (m+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    simp [p,pow_succ] at H ⊢
    have hb : 0 < (2 ^ m : ℝ)⁻¹ := by positivity
    nlinarith [H, hb]
  let f (z : (univ : Set ℝ)) : ℚ := if ∃ n, z.val = p n then 1 else 0
  have same (n : ℕ) (z : W n) : f ⟨z.val,trivial⟩ = spike (p n) ⟨z.val,trivial⟩ := by
    unfold f spike
    congr 1
    apply propext
    constructor
    · rintro ⟨m,hm⟩
      obtain h|h|h := lt_trichotomy m n
      · have := sep h; have := z.property.2; have := (memW m).1; linarith
      · simpa [h] using hm
      · have := sep h; have := z.property.1; have := (memW m).2; linarith
    · exact fun h => ⟨n,h⟩
  let F := e univ isOpen_univ f
  have nonz (n : ℕ) : F.val (p n) (j (p n)) ≠ 0 := by
    have H := hn univ (W n) isOpen_univ isOpen_Ioo (subset_univ _) f ⟨_,memW n⟩ (j (p n))
    rw [funext (same n)] at H
    exact H.symm.trans (hn univ (W n) isOpen_univ isOpen_Ioo (subset_univ _) (spike (p n)) ⟨_,memW n⟩ _) ▸ hj (p n)
  obtain ⟨V,hV,h0,t,ht⟩ := F.property.2.2 0 trivial
  have lim : Filter.Tendsto p Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (lim (hV.mem_nhds h0))
  have hit (n : ℕ) : j (p (N+n)) ∈ t := by
    by_contra h
    exact nonz _ (ht _ ⟨hN _ (by omega),trivial⟩ _ h)
  have inj : Function.Injective (fun n : ℕ => (⟨_,hit n⟩ : ↥t)) := by
    intro m n h
    have H := congrArg Subtype.val h
    have A : p (N+m) ∈ S (j (p (N+m))) := by
      by_contra hh
      exact nonz _ ((F.property.2.1 _).1 _ trivial hh)
    change j (p (N+m)) = j (p (N+n)) at H
    rw [H] at A
    have eqp : p (N+m) = p (N+n) := singletonSupport _ A
    rcases lt_trichotomy m n with h|h|h
    · have := sep (show N+m < N+n by omega); linarith [pos (N+m)]
    · exact h
    · have := sep (show N+n < N+m by omega); linarith [pos (N+m)]
  exact (Finite.of_injective _ inj).false
