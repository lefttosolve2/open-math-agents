import OMAStatements.S_mo_159897


noncomputable section
namespace D8Entropy
open scoped BigOperators Topology
open Filter

def ent {n : ℕ} (x : Fin n → ℝ) : ℝ := -(∑ i, x i * Real.log (x i))
def obj {n : ℕ} (x w : Fin n → ℝ) : ℝ := -(∑ i, x i * w i)
def p : Fin 2 → ℝ := fun _ => 1/2
def coeff (k : ℕ) (i : Fin 2) : ℝ := Real.log (1/2) + if i=0 then 1/((k : ℝ)+1) else 0

lemma p_mem : p ∈ stdSimplex ℝ (Fin 2) := by
  constructor
  · intro i; norm_num [p]
  · norm_num [p,Fin.sum_univ_two]

lemma unique_entropy (x : Fin 2 → ℝ) (hx : x ∈ stdSimplex ℝ (Fin 2)) (hne : x ≠ p) :
    ent x < ent p := by
  have hs : x 0+x 1=1 := by simpa [Fin.sum_univ_two] using hx.2
  have h01 : x 0 ≠ x 1 := by
    intro he
    apply hne
    funext i
    fin_cases i <;> dsimp [p] <;> linarith
  have hJ : ((1/2 : ℝ)*x 0+(1/2)*x 1)*Real.log ((1/2 : ℝ)*x 0+(1/2)*x 1) <
      (1/2 : ℝ)*(x 0*Real.log (x 0))+(1/2)*(x 1*Real.log (x 1)) :=
    Real.strictConvexOn_mul_log.2 (hx.1 0) (hx.1 1) h01
      (by norm_num) (by norm_num) (by norm_num)
  have hm : (1/2 : ℝ)*x 0+(1/2)*x 1=1/2 := by linarith
  rw [hm] at hJ
  dsimp [ent,p]
  simp only [Fin.sum_univ_two]
  linarith

lemma coeff_tendsto (i : Fin 2) :
    Tendsto (fun k => coeff k i) atTop (𝓝 (Real.log (p i))) := by
  fin_cases i
  · simpa [coeff,p] using
      (tendsto_const_nhds (x := Real.log (1/2))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ => (1 : ℝ)/((k : ℝ)+1)) atTop (𝓝 0))
  · simpa [coeff,p] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.log (1/2 : ℝ)) atTop
        (𝓝 (Real.log (1/2 : ℝ))))

lemma optimizer_zero (k : ℕ) (x : Fin 2 → ℝ) (hx : x ∈ stdSimplex ℝ (Fin 2))
    (hopt : ∀ y ∈ stdSimplex ℝ (Fin 2), obj y (coeff k) ≤ obj x (coeff k)) : x 0=0 := by
  have hy : (![0,1] : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) := by
    norm_num [stdSimplex,Fin.forall_fin_two,Fin.sum_univ_two]
  have hh := hopt ![0,1] hy
  have hs : x 0+x 1=1 := by simpa [Fin.sum_univ_two] using hx.2
  have hl : x 0*Real.log (1/2)+x 1*Real.log (1/2)=Real.log (1/2) := by
    rw [← add_mul,hs,one_mul]
  norm_num [obj,coeff,Fin.sum_univ_two] at hh
  have hmul : x 0 * ((k : ℝ)+1)⁻¹ ≤ 0 := by nlinarith
  have hp : 0 < ((k : ℝ)+1)⁻¹ := by positivity
  apply le_antisymm ?_ (hx.1 0)
  by_contra hn
  have hhpos := mul_pos (lt_of_not_ge hn) hp
  linarith

lemma full : ¬ (∀ (n : ℕ) (E : Set (Fin n → ℝ)) (p : Fin n → ℝ)
        (c : ℕ → Fin n → ℝ),
      IsClosed E → Convex ℝ E →
      (∀ x ∈ E, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1) →
      p ∈ E → (∀ i, 0 < p i) →
      (∀ x ∈ E, x ≠ p → ent x < ent p) →
      (∀ i, Tendsto (fun k => c k i) atTop (𝓝 (Real.log (p i)))) →
      ∃ q : ℕ → Fin n → ℝ,
        (∀ k, q k ∈ E ∧ ∀ x ∈ E, obj x (c k) ≤ obj (q k) (c k)) ∧
        Tendsto q atTop (𝓝 p)) := by
  intro h
  obtain ⟨q,hq,ht⟩ := h 2 (stdSimplex ℝ (Fin 2)) p coeff
    (isClosed_stdSimplex ℝ (Fin 2)) (convex_stdSimplex ℝ (Fin 2))
    (fun x hx => hx) p_mem (fun i => by norm_num [p]) unique_entropy coeff_tendsto
  have hz (k : ℕ) : q k 0=0 := optimizer_zero k (q k) (hq k).1 (hq k).2
  have hc : Tendsto (fun k => q k 0) atTop (𝓝 (p 0)) :=
    ((continuous_apply 0).tendsto p).comp ht
  have he : (fun k => q k 0)=(fun _ : ℕ => (0 : ℝ)) := funext hz
  rw [he] at hc
  have hh : (0 : ℝ)=p 0 := tendsto_nhds_unique tendsto_const_nhds hc
  norm_num [p] at hh

end D8Entropy

theorem OMA.solution : type_of% @OMA.S_mo_159897.main := by
  exact D8Entropy.full
