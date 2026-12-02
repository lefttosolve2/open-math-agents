import OMAStatements.S_mo_483128

open OMA.S_mo_483128

namespace IntervalIndex
open Set Filter
open scoped Topology

theorem osc_cont : Continuous oscillate := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    have h : Tendsto (fun x : ℝ => x*(1-x)*Real.sin (Real.pi/(2*x))) (𝓝 0) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have major : Tendsto (fun x : ℝ => |x*(1-x)|) (𝓝 0) (𝓝 0) := by
        have h0 := (show Continuous (fun x : ℝ => |x*(1-x)|) by fun_prop).continuousAt (x := 0)
        simpa [ContinuousAt] using h0
      refine squeeze_zero (fun _ => abs_nonneg _) (fun x => ?_) major
      change |(x*(1-x))*Real.sin (Real.pi/(2*x))| ≤ |x*(1-x)|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    change Tendsto (fun x : ℝ => x+(x*(1-x))*Real.sin (Real.pi/(2*x))) (𝓝 0) (𝓝 (oscillate 0))
    rw [show oscillate 0=0 by simp [oscillate]]
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).add h
  · unfold oscillate
    fun_prop (disch := positivity)

theorem osc_maps : MapsTo oscillate unitSeg unitSeg := by
  intro x hx
  obtain ⟨lo,hi⟩ := hx
  have w : 0≤x*(1-x) := mul_nonneg lo (sub_nonneg.mpr hi)
  have s := abs_le.mp (Real.abs_sin_le_one (Real.pi/(2*x)))
  unfold oscillate
  constructor
  · nlinarith [mul_nonneg w (show 0 ≤ Real.sin (Real.pi/(2*x))+1 by linarith),sq_nonneg x]
  · nlinarith [mul_nonneg w (show 0 ≤ 1-Real.sin (Real.pi/(2*x)) by linarith),sq_nonneg (1-x)]

theorem ends (k : ℕ) : 0<leftEnd k ∧ leftEnd k<rightEnd k ∧ rightEnd k<1 := by
  unfold leftEnd rightEnd
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith),
    (div_lt_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) k; linarith)⟩

theorem signs (k : ℕ) : leftEnd k<oscillate (leftEnd k) ∧ oscillate (rightEnd k)<rightEnd k := by
  obtain ⟨h1,h2,h3⟩ := ends k
  have A : Real.pi/(2*leftEnd k) = Real.pi/2 + (k+1 : ℕ)*(2*Real.pi) := by
    unfold leftEnd; push_cast; field_simp; ring
  have B : Real.pi/(2*rightEnd k) = (k+1 : ℕ)*(2*Real.pi) - Real.pi/2 := by
    unfold rightEnd; push_cast; field_simp; ring
  unfold oscillate
  rw [A,B,Real.sin_add_nat_mul_two_pi,Real.sin_nat_mul_two_pi_sub,Real.sin_pi_div_two]
  constructor <;> nlinarith [mul_pos h1 (sub_pos.mpr (h2.trans h3)),mul_pos (h1.trans h2) (sub_pos.mpr h3)]

theorem window_adm (k : ℕ) : admissible oscillate (window k) := by
  obtain ⟨a,b,c⟩ := ends k
  obtain ⟨l,r⟩ := signs k
  refine ⟨isOpen_Ioo,fun x hx => ⟨a.trans hx.1,hx.2.trans c⟩,?_⟩
  intro x hx
  rw [window,frontier_Ioo b] at hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact l.ne'
  · exact r.ne

theorem windows_adm (n : ℕ) : admissible oscillate (windows n) := by
  induction n with
  | zero => simp [windows,admissible]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    obtain ⟨g₁,g₂,g₃⟩ := window_adm n
    refine ⟨h₁.union g₁,union_subset h₂ g₂,?_⟩
    intro x hx
    rcases frontier_union_subset (windows n) (window n) hx with h|h
    · exact h₃ x h.1
    · exact g₃ x h.2

theorem windows_right {x : ℝ} {n : ℕ} (hx : x∈windows n) : ∃ k<n, x∈window k := by
  induction n with
  | zero => exact hx.elim
  | succ n ih =>
    rcases hx with h|h
    · obtain ⟨k,hk,g⟩ := ih h; exact ⟨k,by omega,g⟩
    · exact ⟨n,by omega,h⟩

theorem apart (n : ℕ) : Disjoint (windows n) (window n) := by
  rw [Set.disjoint_left]
  intro x hx hn
  obtain ⟨k,hk,h⟩ := windows_right hx
  have between : rightEnd n<leftEnd k := by
    unfold rightEnd leftEnd
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (k:ℝ)+1≤n := by exact_mod_cast hk
    linarith
  exact (not_lt_of_ge h.1.le) (hn.2.trans between)

theorem ambient_window {I : (ℝ → ℝ) → Set ℝ → ℤ} (rule : IndexRules I) (k : ℕ) :
    I oscillate (window k)=1 := by
  let a := leftEnd k
  let b := rightEnd k
  let c := (a+b)/2
  obtain ⟨ha,hab,hb⟩ := ends k
  have ac : a<c := by dsimp [c,a,b]; linarith
  have cb : c<b := by dsimp [c,a,b]; linarith
  have h : I oscillate (Ioo a b) = I (fun _ => c) (Ioo a b) := by
    let H := fun p : ℝ × ℝ => (1-p.1)*oscillate p.2 + p.1*c
    apply rule.homotopy H ha hab hb
    · exact ((continuous_const.sub continuous_fst).mul (osc_cont.comp continuous_snd)).add (continuous_fst.mul continuous_const)
    · intro t ht x hx
      have fx := osc_maps hx
      obtain ⟨t₁,t₂⟩ := ht
      obtain ⟨f₁,f₂⟩ := fx
      have hc : c∈unitSeg := ⟨(ha.trans ac).le,(cb.trans hb).le⟩
      exact (convex_Icc (0:ℝ) 1) ⟨f₁,f₂⟩ hc (sub_nonneg.mpr t₂) t₁ (by ring)
    · intro x _; simp [H]
    · intro x _; simp [H]
    · intro t ht
      obtain ⟨l,r⟩ := signs k
      change a<oscillate a at l
      change oscillate b<b at r
      have strict (x y z : ℝ) (hx : z<x) (hy : z<y) : z<(1-t)*x+t*y := by
        have h1 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (min_le_left x y))
        have h2 := mul_nonneg ht.1 (sub_nonneg.mpr (min_le_right x y))
        nlinarith [lt_min hx hy]
      refine ⟨(strict _ _ _ l ac).ne',?_⟩
      have := strict _ _ (-b) (neg_lt_neg r) (neg_lt_neg cb)
      dsimp [H]
      linarith
  exact h.trans (rule.constant ha ac cb hb)

theorem all_indices {I : (ℝ → ℝ) → Set ℝ → ℤ} (rule : IndexRules I) (n : ℕ) :
    I oscillate (windows n)=(n:ℤ) := by
  induction n with
  | zero => simpa [windows] using rule.empty oscillate
  | succ n ih =>
    rw [windows,rule.add osc_cont osc_maps (windows_adm n) (window_adm n) (apart n) (windows_adm (n+1)),
      ih,ambient_window rule]
    push_cast
    rfl


theorem finite_values {X : Type*} [TopologicalSpace X] (F : Set X) (m : ℕ)
    (C : Fin m → Set X) (cover : F=⋃ i, C i) (conn : ∀ i, IsPreconnected (C i))
    (v : Set X → ℤ)
    (locality : ∀ U V, avoids F U → avoids F V → F∩U=F∩V → v U=v V) :
    ∃ M : ℤ, ∀ U, avoids F U → |v U|<M := by
  classical
  let code := fun (U : Set X) => {i : Fin m | C i ⊆ U}
  have trace (U : Set X) (good : avoids F U) (i : Fin m) (p : X) (hp : p∈C i) :
      p∈U ↔ i∈code U := by
    constructor
    · intro hu
      apply (conn i).subset_of_closure_inter_subset good.1 ⟨p,hp,hu⟩
      intro x hx
      by_contra outside
      have fixed : x∈F := cover ▸ Set.mem_iUnion_of_mem i hx.2
      have boundary : x∈frontier U := ⟨hx.1, fun h => outside (interior_subset h)⟩
      exact Set.disjoint_left.mp good.2 fixed boundary
    · intro h; exact h hp
  let values := fun (s : Set (Fin m)) => if h : ∃ U, avoids F U ∧ code U=s then |v h.choose| else 0
  obtain ⟨bound,hb⟩ := (Set.finite_range values).bddAbove
  refine ⟨bound+1,fun U hU => ?_⟩
  have ex : ∃ V, avoids F V ∧ code V=code U := ⟨U,hU,rfl⟩
  have V := ex.choose_spec
  have eqv : v U=v ex.choose := by
    apply locality U ex.choose hU V.1
    ext x
    by_cases hx : x∈F
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover ▸ hx)
      simp only [mem_inter_iff,hx,true_and,trace U hU i x hi,trace ex.choose V.1 i x hi,V.2]
    · simp [hx]
  have le := hb (Set.mem_range_self (code U) : values (code U) ∈ Set.range values)
  have lt : values (code U) < bound+1 := by omega
  simpa only [values,dif_pos ex,←eqv] using lt

theorem concrete_degree (n : ℕ) :
    ∑ k ∈ Finset.range n, localDegree oscillate (leftEnd k) (rightEnd k) = (n:ℤ) := by
  have unit (k : ℕ) : localDegree oscillate (leftEnd k) (rightEnd k)=1 := by
    obtain ⟨a,b⟩ := signs k
    simp [localDegree,b,not_lt.mpr a.le]
  simp [unit]

end IntervalIndex

theorem OMA.solution : type_of% @OMA.S_mo_483128.main :=
  ⟨IntervalIndex.osc_cont, IntervalIndex.osc_maps, IntervalIndex.windows_adm,
    fun _ => IntervalIndex.all_indices, IntervalIndex.concrete_degree,
    fun _ _ => IntervalIndex.finite_values⟩
