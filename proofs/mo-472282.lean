import OMAStatements.S_mo_472282
open scoped ContDiff Manifold
open OMA.S_mo_472282
namespace OMA
noncomputable section
abbrev P (n : ℕ) := (Fin n → ℝ) × (Fin (n+1) → ℝ)
def weights {n : ℕ} (p : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons (1 - ∑ i, p i) p
def U (n : ℕ) : Set (P n) := {p | ∀ i, 0 < weights p.1 i}
lemma cw {n : ℕ} (i : Fin (n+1)) : Continuous (fun p : P n => weights p.1 i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const.sub (continuous_finsetSum _ (fun j _ => (continuous_apply j).comp continuous_fst))
  · exact (continuous_apply j).comp continuous_fst
lemma ou (n : ℕ) : IsOpen (U n) := by
  change IsOpen {p : P n | ∀ i, 0 < weights p.1 i}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (cw i))
def decode {n : ℕ} (M : ↥(momentMatrices (n+1))) : P n :=
  (fun i => M.val 0 i.succ, fun i => M.val 1 i / M.val 0 i)
lemma row0 {n : ℕ} (M : ↥(momentMatrices (n+1))) :
    weights (decode M).1 = M.val 0 := by
  obtain ⟨c,x,hs,hp,hm⟩ := M.property
  have h0 : M.val 0 = c := by funext i; simpa using hm 0 i
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 1 - ∑ j : Fin n, M.val 0 j.succ = M.val 0 0
    rw [h0]
    rw [Fin.sum_univ_succ] at hs
    linarith
  · rfl
lemma positive {n : ℕ} (M : ↥(momentMatrices (n+1))) (i) : 0 < M.val 0 i := by
  obtain ⟨c,x,hs,hp,hm⟩ := M.property
  simpa [hm] using hp i
lemma du {n : ℕ} (M : ↥(momentMatrices (n+1))) : decode M ∈ U n := by
  intro i
  rw [row0]
  exact positive M i
def encode {n : ℕ} (p : ↥(U n)) : ↥(momentMatrices (n+1)) :=
  ⟨fun k i => weights p.val.1 i * p.val.2 i ^ k,
   weights p.val.1, p.val.2, by simp [weights, Fin.sum_univ_succ], p.property, by intros; rfl⟩
lemma ed {n : ℕ} (M : ↥(momentMatrices (n+1))) : encode ⟨decode M, du M⟩ = M := by
  apply Subtype.ext
  funext k i
  change weights (decode M).1 i * (M.val 1 i / M.val 0 i)^k = M.val k i
  rw [row0]
  obtain ⟨c,x,hs,hp,hm⟩ := M.property
  simp only [hm, pow_zero, mul_one, pow_one]
  rw [mul_div_cancel_left₀ _ (ne_of_gt (hp i))]
lemma de {n : ℕ} (p : ↥(U n)) : decode (encode p) = p.val := by
  apply Prod.ext
  · funext i; simp [decode, encode, weights]
  · funext i
    change (weights p.val.1 i * p.val.2 i ^ 1) / (weights p.val.1 i * p.val.2 i ^ 0) = p.val.2 i
    simpa using mul_div_cancel_left₀ (p.val.2 i) (ne_of_gt (p.property i))
def home (n : ℕ) : ↥(momentMatrices (n+1)) ≃ₜ ↥(U n) where
  toFun M := ⟨decode M, du M⟩
  invFun := encode
  left_inv := ed
  right_inv p := Subtype.ext (de p)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_pi (fun i => (continuous_apply i.succ).comp ((continuous_apply 0).comp continuous_subtype_val))
    · apply continuous_pi
      intro i
      exact ((continuous_apply i).comp ((continuous_apply 1).comp continuous_subtype_val)).div
        ((continuous_apply i).comp ((continuous_apply 0).comp continuous_subtype_val)) (fun M => ne_of_gt (positive M i))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi; intro k
    apply continuous_pi; intro i
    exact ((cw i).comp continuous_subtype_val).mul (((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).pow k)
end
end OMA
open OMA
theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  intro n
  classical
  let L : P n ≃L[ℝ] Model n := ContinuousLinearEquiv.ofFinrankEq (by simp [P, Model, Module.finrank_prod, finrank_euclideanSpace]; omega)
  have hne : Nonempty ↥(momentMatrices (n+1)) := by
    refine ⟨⟨fun k i => (1 / (n+1 : ℝ)) * (0 : ℝ)^k, ?_⟩⟩
    refine ⟨fun _ => 1 / (n+1 : ℝ), fun _ => 0, ?_, ?_, by intros; rfl⟩
    · simp [ne_of_gt (show (0 : ℝ) < n + 1 by positivity)]
    · intro i; positivity
  letI := hne
  let f : ↥(momentMatrices (n+1)) → Model n := fun M => L ((home n M).val)
  have hf : Topology.IsOpenEmbedding f :=
    L.toHomeomorph.isOpenEmbedding.comp ((ou n).isOpenEmbedding_subtypeVal.comp (home n).isOpenEmbedding)
  let e := hf.toOpenPartialHomeomorph f
  have he : e.source = Set.univ := by rfl
  letI := e.singletonChartedSpace he
  refine ⟨inferInstance, ?_⟩
  letI := e.singleton_hasGroupoid he (contDiffGroupoid ∞ (𝓘(ℝ, Model n)))
  exact IsManifold.mk
