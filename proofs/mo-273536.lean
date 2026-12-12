import OMAStatements.S_mo_273536
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_273536 Finset
namespace Grouping
variable {n : ℕ} {G : Gram n} {x y : Vec n}

lemma scale (G : Gram n) (x y : Vec n) (a b : ℝ) :
    form G (a • x) (b • y) = a * b * form G x y := by
  unfold form
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

noncomputable def unitVec (x : Vec n) : Vec n := ‖x‖⁻¹ • x

def region (n : ℕ) : Set (Vec n × Vec n) :=
  (Metric.sphere (0 : Vec n) 1 ×ˢ Metric.sphere (0 : Vec n) 1) ∩
    {p | ∀ i, p.1 i * p.2 i = 0}

lemma compact_region (n : ℕ) : IsCompact (region n) := by
  apply ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_eq (by fun_prop) continuous_const

lemma normalize (h : feasible x y) : (unitVec x, unitVec y) ∈ region n := by
  refine ⟨⟨?_,?_⟩, ?_⟩
  · simpa [Metric.mem_sphere,dist_zero_right,unitVec] using norm_smul_inv_norm (𝕜 := ℝ) h.1
  · simpa [Metric.mem_sphere,dist_zero_right,unitVec] using norm_smul_inv_norm (𝕜 := ℝ) h.2.1
  · intro i
    rcases mul_eq_zero.mp (h.2.2 i) with hi|hi <;> simp [unitVec,hi]

lemma valid {p : Vec n × Vec n} (hp : p ∈ region n) : feasible p.1 p.2 := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hp
  simp only [Metric.mem_sphere,dist_zero_right] at h₁ h₂
  exact ⟨fun h => by simp [h] at h₁,fun h => by simp [h] at h₂,h₃⟩

lemma exists_pair (hn : 2 ≤ n) : (region n).Nonempty := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let x : Vec n := fun i => if i = a then 1 else 0
  let y : Vec n := fun i => if i = b then 1 else 0
  refine ⟨(unitVec x, unitVec y), normalize ⟨?_,?_,?_⟩⟩
  · intro h
    have := congrFun h a
    simp [x] at this
  · intro h
    have := congrFun h b
    simp [y] at this
  · intro i
    have hab : a ≠ b := by simp [a,b]
    by_cases ha : i = a <;> simp [x,y,ha,hab]

lemma invariant_corr (G : Gram n) (h : feasible x y) :
    corrSq G (unitVec x) (unitVec y) = corrSq G x y := by
  have hx := inv_ne_zero (norm_ne_zero_iff.mpr h.1)
  have hy := inv_ne_zero (norm_ne_zero_iff.mpr h.2.1)
  unfold corrSq unitVec
  rw [scale, scale, scale]
  rw [mul_pow, show (‖x‖⁻¹ * ‖x‖⁻¹ * form G x x) * (‖y‖⁻¹ * ‖y‖⁻¹ * form G y y) =
    (‖x‖⁻¹ * ‖y‖⁻¹)^2 * (form G x x * form G y y) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (mul_ne_zero hx hy))


lemma positive (hg : ∀ x, x ≠ 0 → 0 < form G x x) (h : feasible x y) :
    0 < form G x x * form G y y := mul_pos (hg _ h.1) (hg _ h.2.1)

lemma cform (G : Gram n) (a b : Vec n × Vec n → Vec n) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => form G (a p) (b p)) := by
  unfold form
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (((continuous_apply i).comp ha).mul continuous_const).mul ((continuous_apply j).comp hb)

lemma corr_cont (hg : ∀ x, x ≠ 0 → 0 < form G x x) :
    ContinuousOn (fun p : Vec n × Vec n => corrSq G p.1 p.2) (region n) := by
    have hxy := cform G Prod.fst Prod.snd continuous_fst continuous_snd
    have hxx := cform G Prod.fst Prod.fst continuous_fst continuous_fst
    have hyy := cform G Prod.snd Prod.snd continuous_snd continuous_snd
    exact (hxy.pow 2).continuousOn.div (hxx.mul hyy).continuousOn
      (fun p hp => (positive hg (valid hp)).ne')
 
lemma hasMax (hn : 2 ≤ n) (hg : ∀ x, x ≠ 0 → 0 < form G x x) :
    ∃ p ∈ region n, ∀ q ∈ region n, corrSq G q.1 q.2 ≤ corrSq G p.1 p.2 := by
  obtain ⟨p,hp,hmax⟩ := (compact_region n).exists_isMaxOn (exists_pair hn) (corr_cont hg)
  exact ⟨p,hp,fun _ hq => hmax hq⟩

lemma attains (hn : 2 ≤ n) (hg : ∀ x, x ≠ 0 → 0 < form G x x) :
    ∃ x y, best G x y := by
  obtain ⟨p,hp,hmax⟩ := hasMax hn hg
  refine ⟨p.1, p.2, valid hp, ?_⟩
  intro u v huv
  apply (div_le_div_iff₀ (positive hg huv) (positive hg (valid hp))).mp
  change corrSq G u v ≤ corrSq G p.1 p.2
  rw [← invariant_corr G huv]
  exact hmax (unitVec u, unitVec v) (normalize huv)

lemma split_optimal (hg : ∀ x, x ≠ 0 → 0 < form G x x) (h : best G x y) :
    optimal G (univ.filter fun i => x i ≠ 0) := by
  let s := univ.filter fun i => x i ≠ 0
  have hs (i) : i ∈ s ↔ x i ≠ 0 := by simp [s]
  have hy (i) (hi : i ∈ s) : y i = 0 :=
    (mul_eq_zero.mp (h.1.2.2 i)).resolve_left ((hs i).mp hi)
  refine ⟨?_,?_,x,y,⟨h.1.1,h.1.2.1,?_,hy⟩,?_⟩
  · by_contra h0
    exact h.1.1 (funext fun i => by
      by_contra hi
      exact h0 ⟨i,(hs i).mpr hi⟩)
  · by_contra h0
    exact h.1.2.1 (funext fun i => hy i (by
      by_contra hi
      exact h0 ⟨i,mem_compl.mpr hi⟩))
  · intro i hi
    exact not_ne_iff.mp (mt (hs i).mpr hi)
  · intro t u v ht
    have hv : feasible u v := by
      refine ⟨ht.1,ht.2.1,fun i => ?_⟩
      by_cases hi : i ∈ t
      · rw [ht.2.2.2 i hi, mul_zero]
      · rw [ht.2.2.1 i hi, zero_mul]
    exact (div_le_div_iff₀ (positive hg hv) (positive hg h.1)).mpr (h.2 u v hv)

end Grouping

theorem OMA.solution : type_of% @OMA.S_mo_273536.main := by
  intro n hn G hg
  exact ⟨Grouping.attains hn hg, fun _ _ => Grouping.split_optimal hg⟩




