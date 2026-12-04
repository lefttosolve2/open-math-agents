import OMAStatements.S_arxiv_2006_08012

/-! Lemma 2.2 of Altschuler and Boix-Adserà, arXiv:2006.08012.
Credit: @ordinarybob. We keep one total mass plus n−1 entries of each
marginal. Extremality makes these measurements injective on the support. -/
namespace OMA.TransportSparsity
open Finset OMA.S_arxiv_2006_08012
open scoped Classical

private abbrev Tensor (n k : ℕ) := (Fin k → Fin n) → ℝ

private noncomputable def extend {ι : Type*} (S : Finset ι) : (S → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f j := if h : j ∈ S then f ⟨j,h⟩ else 0
  map_add' f g := by
    ext j
    by_cases h : j ∈ S <;> simp [h]
  map_smul' r f := by
    ext j
    by_cases h : j ∈ S <;> simp [h]

private noncomputable def mass {n k : ℕ} : Tensor n k →ₗ[ℝ] ℝ where
  toFun f := ∑ j, f j
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum]

private noncomputable def marginalMap {n k : ℕ} (i : Fin k) (l : Fin n) :
    Tensor n k →ₗ[ℝ] ℝ where
  toFun f := marginal f i l
  map_add' f g := by simp [marginal,Finset.sum_add_distrib]
  map_smul' r f := by simp [marginal,Finset.mul_sum]

private theorem total_marginal {n k : ℕ} (f : Tensor n k) (i : Fin k) :
    ∑ l, marginal f i l = mass f := by
  change _ = ∑ j, f j
  simp_rw [marginal,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem uniform_positive {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hp : ∀ j ∈ S, 0 < g j) : ∃ t > 0, ∀ j ∈ S, t ≤ g j := by
  classical
  by_cases he : S.Nonempty
  · refine ⟨S.inf' he g,?_,fun j hj => Finset.inf'_le g hj⟩
    exact (Finset.lt_inf'_iff ..).mpr hp
  · exact ⟨1,by norm_num,fun j hj => (he ⟨j,hj⟩).elim⟩

/-- An extreme point admits no nonzero support-preserving perturbation
with vanishing marginals. -/
private theorem perturbation_zero {n k : ℕ} {μ : Fin k → Fin n → ℝ} {P : Tensor n k}
    (he : P ∈ (transportPolytope μ).extremePoints ℝ) (D : Tensor n k)
    (hs : ∀ j, P j = 0 → D j = 0) (hm : ∀ i l, marginal D i l = 0) : D = 0 := by
  classical
  obtain ⟨hP,vertex⟩ := mem_extremePoints_iff_left.mp he
  let S := Finset.univ.filter fun j => P j ≠ 0
  have hpos (j) (hj : j ∈ S) : 0 < P j / (|D j|+1) := by
    have h := lt_of_le_of_ne (hP.1 j) (Ne.symm (Finset.mem_filter.mp hj).2)
    exact div_pos h (by positivity)
  obtain ⟨t,ht,htj⟩ := uniform_positive S (fun j => P j / (|D j|+1)) hpos
  have hbound (j) : |t*D j| ≤ P j := by
    by_cases h : P j = 0
    · simp [h,hs j h]
    · have h' := (le_div_iff₀ (by positivity : 0 < |D j|+1)).mp
        (htj j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      rw [abs_mul,abs_of_pos ht]
      linarith
  have hp : P+t • D ∈ transportPolytope μ := by
    refine ⟨fun j => ?_,fun i l => ?_⟩
    · change 0 ≤ P j+t*D j
      linarith [(abs_le.mp (hbound j)).1]
    · change marginalMap i l (P+t • D) = _
      rw [map_add,map_smul]
      change marginal P i l + t * marginal D i l = _
      rw [hm,mul_zero,add_zero]
      exact hP.2 i l
  have hn : P-t • D ∈ transportPolytope μ := by
    refine ⟨fun j => ?_,fun i l => ?_⟩
    · change 0 ≤ P j-t*D j
      linarith [(abs_le.mp (hbound j)).2]
    · change marginalMap i l (P-t • D) = _
      rw [map_sub,map_smul]
      change marginal P i l - t * marginal D i l = _
      rw [hm,mul_zero,sub_zero]
      exact hP.2 i l
  have eq := vertex _ hp _ hn (mem_openSegment_add_sub (𝕜 := ℝ) P (t • D))
  ext j
  have h := congrFun eq j
  change P j+t*D j=P j at h
  exact (mul_eq_zero.mp (show t*D j=0 by linarith)).resolve_left ht.ne'

private theorem compressed_injective {n k : ℕ} {μ : Fin k → Fin (n+1) → ℝ} {P : Tensor (n+1) k}
    (he : P ∈ (transportPolytope μ).extremePoints ℝ) :
    ∃ L : ((Finset.univ.filter fun j => P j ≠ 0) → ℝ) →ₗ[ℝ] (ℝ × (Fin k × Fin n → ℝ)),
      Function.Injective L := by
  classical
  let S := Finset.univ.filter fun j => P j ≠ 0
  let sample : Tensor (n+1) k →ₗ[ℝ] (ℝ × (Fin k × Fin n → ℝ)) :=
    mass.prod (LinearMap.pi (fun il : Fin k × Fin n => marginalMap il.1 il.2.castSucc))
  let L := sample.comp (extend S)
  refine ⟨L,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro f hf
  let D := extend S f
  have ht : mass D = 0 := congrArg Prod.fst hf
  have hprev (i : Fin k) (l : Fin n) : marginal D i l.castSucc=0 :=
    congrFun (congrArg Prod.snd hf) (i,l)
  have hfull (i : Fin k) (l : Fin (n+1)) : marginal D i l = 0 := by
    refine Fin.lastCases ?_ (fun j => hprev i j) l
    have h := total_marginal D i
    rw [Fin.sum_univ_castSucc,ht] at h
    simpa only [hprev,Finset.sum_const_zero,zero_add] using h
  have zero := perturbation_zero he D (fun j hj => by simp [D,extend,S,hj]) hfull
  funext j
  have h := congrFun zero j.val
  simpa [D,extend,j.prop] using h

theorem support_bound (n k : ℕ) (μ : Fin k → Fin n → ℝ) (P : Tensor n k)
    (he : P ∈ (transportPolytope μ).extremePoints ℝ) :
    (Finset.univ.filter (fun j => P j ≠ 0)).card ≤ n*k-k+1 := by
  classical
  cases n with
  | zero =>
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin k → Fin 0))) (p := fun j => P j≠0)
    cases k with
    | zero => simpa using h
    | succ k => simp
  | succ n =>
    obtain ⟨L,hL⟩ := compressed_injective he
    have h := LinearMap.finrank_le_finrank_of_injective hL
    rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at h
    simpa only [Nat.succ_mul,Nat.add_sub_cancel,add_comm 1,mul_comm k n] using h

end OMA.TransportSparsity

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := OMA.TransportSparsity.support_bound
