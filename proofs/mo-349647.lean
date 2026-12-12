import OMAStatements.S_mo_349647
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_349647
open scoped RealInnerProductSpace
namespace SignGraph
variable {n d : ℕ} {a : ℝ} {A B : Code n} {V W : Frame n d}

lemma matchGram (X Y : Frame n d) (h : ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫)
    (u : Finset (Fin n)) : ∃ T : Vec d ≃ₗᵢ[ℝ] Vec d, ∀ i ∈ u, T (X i) = Y i := by
  induction u using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _,by simp⟩
  | @insert i u hi ih =>
    obtain ⟨T,hT⟩ := ih
    have he : ‖T (X i)‖ = ‖Y i‖ := by
      rw [T.norm_map,norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner,h]
    let U := (Submodule.span ℝ {T (X i) - Y i})ᗮ
    refine ⟨T.trans U.reflection,?_⟩
    intro j hj
    change U.reflection (T (X j)) = _
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Submodule.reflection_sub he
    rw [← hT j hj]
    apply Submodule.reflection_mem_subspace_eq_self
    unfold U
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
      T.inner_map_map,h,hT j hj,sub_self]

lemma gram (hw : realizes a B W) (σ : Perm n) (i j : Fin n) :
    ⟪W (σ i),W (σ j)⟫ = B (σ i) (σ j) * (if i = j then 1 else a) := by
  simp [hw.2,σ.injective.eq_iff]

lemma unitSwitch (x y : ℝ) (hx : x*x = 1) (hy : y*y = 1) : x*y*(x*y) = 1 := by
  rw [show x*y*(x*y) = x*x*(y*y) by ring,hx,hy,mul_one]

lemma switch_signs (h : signs A) (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) :
    signs (switched A s) := by
  refine ⟨fun i j => unitSwitch _ _ (unitSwitch _ _ (hs i) (hs j)) (h.1 i j),?_,?_⟩
  · intro i
    rw [switched,hs,h.2.1,mul_one]
  intro i j
  rw [switched,switched,mul_comm (s i),h.2.2 i j]

lemma normalized (hv : realizes a A V) (r : Fin n) :
    realizes a (rooted A r) (fun i => A r i • V i) ∧ ∀ j, rooted A r r j = 1 := by
  refine ⟨⟨switch_signs hv.1 _ (hv.1.1 r),?_⟩,?_⟩
  · intro i j
    rw [real_inner_smul_left,real_inner_smul_right,hv.2,rooted,switched]
    ring
  intro j
  rw [rooted,switched,hv.1.2.1,one_mul,hv.1.1]

def switches (A B : Code n) (σ : Perm n) : Prop :=
  ∃ s : Fin n → ℝ, (∀ i, s i * s i = 1) ∧ iso (switched A s) B σ

lemma to_motion (hv : realizes a A V) (hw : realizes a B W) (σ : Perm n)
    (h : switches A B σ) : motion V W σ := by
  obtain ⟨s,hs,h⟩ := h
  have hm : ∀ i j, ⟪V i,V j⟫ = ⟪s i • W (σ i),s j • W (σ j)⟫ := by
    intro i j
    rw [real_inner_smul_left,real_inner_smul_right,hv.2,gram hw σ,h i j,switched]
    calc
      _ = s i*s i*(s j*s j)*(A i j * (if i=j then 1 else a)) := by rw [hs,hs]; ring
      _ = _ := by ring
  obtain ⟨T,hT⟩ := matchGram V (fun i => s i • W (σ i)) hm Finset.univ
  exact ⟨T,s,hs,fun i => hT i (Finset.mem_univ i)⟩

lemma to_switch (hv : realizes a A V) (hw : realizes a B W) (ha : 0 < a)
    (σ : Perm n) (h : motion V W σ) : switches A B σ := by
  obtain ⟨T,s,hs,ht⟩ := h
  refine ⟨s,hs,?_⟩
  intro i j
  have hh := T.inner_map_map (V i) (V j)
  rw [ht,ht,real_inner_smul_left,real_inner_smul_right,hv.2,gram hw σ] at hh
  have hn : (if i=j then (1:ℝ) else a) ≠ 0 := by split; exact one_ne_zero; exact ha.ne'
  apply mul_right_cancel₀ hn
  rw [switched,mul_assoc (s i * s j),← hh]
  calc
    _ = s i*s i*(s j*s j)*(B (σ i) (σ j) * (if i=j then 1 else a)) := by rw [hs,hs]; ring
    _ = _ := by ring

lemma orthogonal (hv : realizes 0 A V) (hw : realizes 0 B W) (σ : Perm n) :
    motion V W σ := by
  have h : ∀ i j, ⟪V i,V j⟫ = ⟪W (σ i),W (σ j)⟫ := by
    intro i j
    rw [hv.2,gram hw σ]
    by_cases e : i = j
    · simp [e,hv.1.2.1,hw.1.2.1]
    simp [e]
  obtain ⟨T,ht⟩ := matchGram V (W ∘ σ) h Finset.univ
  exact ⟨T,fun _ => 1,by simp,fun i => by simpa using ht i (Finset.mem_univ i)⟩


lemma unswitch {σ : Perm n} (s t : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (ht : ∀ i, t i * t i = 1) (h : iso (switched A s) (switched B t) σ) :
    switches A B σ := by
  refine ⟨fun i => s i * t (σ i),fun i => unitSwitch _ _ (hs _) (ht _),?_⟩
  intro i j
  have he := h i j
  unfold switched at he ⊢
  calc
    _ = (t (σ i)*t (σ i))*(t (σ j)*t (σ j))*B (σ i) (σ j) := by rw [ht,ht]; ring
    _ = (t (σ i)*t (σ j))*(t (σ i)*t (σ j)*B (σ i) (σ j)) := by ring
    _ = _ := by rw [he]; ring

lemma reroot {σ : Perm n} (h : switches A B σ) (r : Fin n) :
    iso (rooted A r) (rooted B (σ r)) σ := by
  obtain ⟨s,hs,h⟩ := h
  intro i j
  rw [rooted,switched,h r i,h r j,h i j]
  unfold rooted switched
  calc
    _ = (s r*s r)*(s i*s i)*(s j*s j)*(A r i*A r j*A i j) := by ring
    _ = _ := by rw [hs,hs,hs]; ring

lemma act {σ : Perm n} {U : Frame n d} {τ : Perm n}
    (h : motion V W σ) (k : motion W U τ) : motion V U (σ.trans τ) := by
  obtain ⟨T,s,hs,hT⟩ := h
  obtain ⟨S,t,ht,hS⟩ := k
  refine ⟨T.trans S,fun i => s i*t (σ i),fun i => unitSwitch _ _ (hs _) (ht _),?_⟩
  intro i
  change S (T (V i)) = _
  rw [hT,map_smul,hS,smul_smul]
  rfl

lemma reverse {σ : Perm n} (h : motion V W σ) : motion W V σ.symm := by
  obtain ⟨T,s,hs,hT⟩ := h
  refine ⟨T.symm,fun i => s (σ.symm i),fun _ => hs _,?_⟩
  intro i
  apply T.injective
  rw [T.apply_symm_apply,map_smul,hT,σ.apply_symm_apply,smul_smul,hs,one_smul]

lemma moveRoot (hv : realizes a A V) (hw : realizes a B W) (ha : 0 < a)
    (r t : Fin n) : sameRoot A B r t ↔ ∃ σ : Perm n, σ r = t ∧ motion V W σ := by
  constructor
  · rintro ⟨σ,e,h⟩
    exact ⟨σ,e,to_motion hv hw σ (unswitch _ _ (hv.1.1 r) (hw.1.1 t) h)⟩
  rintro ⟨σ,rfl,h⟩
  exact ⟨σ,rfl,reroot (to_switch hv hw ha σ h) r⟩

lemma test (hv : realizes a A V) (ha : 0 < a) (r : Fin n) :
    transitive V ↔ ∀ t, sameRoot A A r t := by
  constructor
  · exact fun h t => (moveRoot hv hv ha r t).mpr (h r t)
  intro h i j
  obtain ⟨σ,hi,hs⟩ := (moveRoot hv hv ha r i).mp (h i)
  obtain ⟨τ,hj,ht⟩ := (moveRoot hv hv ha r j).mp (h j)
  exact ⟨σ.symm.trans τ,by simp [← hi,hj],act (reverse hs) ht⟩

lemma compareRoots (hv : realizes a A V) (hw : realizes a B W)
    (ha : 0 < a) (h : transitive W) (r t : Fin n) :
    (∃ σ, motion V W σ) ↔ sameRoot A B r t := by
  rw [moveRoot hv hw ha]
  constructor
  · rintro ⟨σ,hs⟩
    obtain ⟨τ,he,ht⟩ := h (σ r) t
    exact ⟨σ.trans τ,he,act hs ht⟩
  rintro ⟨σ,_,hσ⟩
  exact ⟨σ,hσ⟩

lemma screen (hv : realizes a A V) (ha : 0 < a) (h : transitive V) (r t : Fin n) :
    (∑ i, ∑ j, rooted A r i j) = ∑ i, ∑ j, rooted A t i j := by
  obtain ⟨σ,_,hs⟩ := (test hv ha r).mp h t
  rw [← Equiv.sum_comp σ (fun i => ∑ j, rooted A t i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp σ (rooted A t (σ i))]
  exact Finset.sum_congr rfl (fun j _ => (hs i j).symm)


lemma total_unit (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) :
    (∏ i, s i) * (∏ i, s i) = 1 := by
  rw [← Finset.prod_mul_distrib]
  simp [hs]

lemma row_law {σ : Perm n} {s : Fin n → ℝ} (h : iso (switched A s) B σ)
    (i : Fin n) :
    products B (σ i) = (s i ^ n) * (∏ j, s j) * products A i := by
  unfold products
  rw [← Equiv.prod_comp σ (B (σ i))]
  simp only [h i,switched,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

lemma oddTest (hv : realizes a A V) (hw : realizes a B W) (ha : 0 < a)
    (hn : Odd n) (σ : Perm n) : motion V W σ ↔ iso (canonical A) (canonical B) σ := by
  constructor
  · intro h
    obtain ⟨s,hs,hiso⟩ := to_switch hv hw ha σ h
    have hp (i : Fin n) : s i ^ n = s i := by
      obtain ⟨k,hk⟩ := hn
      rw [hk,pow_succ,pow_mul,sq,hs,one_pow,one_mul]
    intro i j
    unfold canonical switched
    rw [row_law hiso,row_law hiso,hp,hp,hiso i j,switched]
    calc
      _ = (s i*s i)*(s j*s j)*((∏ k, s k)*(∏ k, s k))*
          (products A i * products A j * A i j) := by ring
      _ = _ := by rw [hs,hs,total_unit s hs]; ring
  intro h
  exact to_motion hv hw σ (unswitch (products A) (products B)
    (fun i => total_unit _ (hv.1.1 i)) (fun i => total_unit _ (hw.1.1 i)) h)

lemma evenTest (hv : realizes a A V) (ha : 0 < a) (hn : Even n) (h : transitive V) :
    (∀ i j, products A i = products A j) ∨ ∑ i, products A i = 0 := by
  by_cases same : ∀ i j, products A i = products A j
  · exact Or.inl same
  right
  push Not at same
  obtain ⟨i,j,he⟩ := same
  obtain ⟨σ,hij,hσ⟩ := h i j
  obtain ⟨s,hs,hiso⟩ := to_switch hv hv ha σ hσ
  have rule (t : Fin n) : products A (σ t) = (∏ k, s k) * products A t := by
    have hp : s t ^ n = 1 := by
      obtain ⟨k,hk⟩ := hn
      rw [hk,← two_mul,pow_mul,sq,hs,one_pow]
    rw [row_law hiso,hp,one_mul]
  have hne : (∏ k, s k) ≠ 1 := by
    intro hc
    have := rule i
    rw [hij,hc,one_mul] at this
    exact he this.symm
  have heq := Equiv.sum_comp σ (products A)
  simp only [rule,← Finset.mul_sum] at heq
  by_contra hnon
  exact hne (mul_right_cancel₀ hnon (heq.trans (one_mul _).symm))

end SignGraph

theorem OMA.solution : type_of% @OMA.S_mo_349647.main := by
  intro n d a A B V W _ _ hv hw
  constructor
  · rintro rfl
    exact SignGraph.orthogonal hv hw
  intro ha
  exact ⟨SignGraph.normalized hv,SignGraph.test hv ha,SignGraph.compareRoots hv hw ha,
    SignGraph.screen hv ha,SignGraph.oddTest hv hw ha,SignGraph.evenTest hv ha⟩

