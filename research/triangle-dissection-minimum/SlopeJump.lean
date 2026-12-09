import ProfileTile
open Set
namespace TriLower

private def away (y h d : ℝ) : Prop := y<h-2*d ∨ y=h ∨ h+2*d<y

private noncomputable def ramp (y x : ℝ) := max (x-y) 0
private noncomputable def stepAt (y x : ℝ) : ℝ := if y<x then 1 else 0
private noncomputable def probe (F : ℝ → ℝ) (h d : ℝ) : ℝ :=
  F (h+2*d)-F (h+d)-F (h-d)+F (h-2*d)

private theorem probe_ramp (a h d : ℝ) (hd : 0<d) (far : away a h d) :
    probe (ramp a) h d = if a=h then d else 0 := by
  rcases far with l|rfl|r
  · simp only [probe,ramp,max_def]
    split_ifs <;> linarith
  · simp only [probe,ramp,max_def,if_true]
    split_ifs <;> linarith
  · simp only [probe,ramp,max_def]
    split_ifs <;> linarith

private theorem probe_step (a h d : ℝ) (hd : 0<d) (far : away a h d) :
    probe (stepAt a) h d=0 := by
  rcases far with l|rfl|r <;> simp only [probe,stepAt] <;> split_ifs <;> linarith

private theorem width_ramps {a g x : ℝ} (u : Bool) (hg : 0≤g) (ne : x≠a) :
    sectionWidth u a g x = ramp (a+(if u then g else -g)) x-ramp a x+
      (if u then g else -g)*stepAt a x := by
  rcases lt_or_gt_of_ne ne with lt|lt <;> cases u <;> simp only [sectionWidth,ramp,stepAt,if_true,Bool.false_eq_true,if_false,max_def] <;>
    split_ifs <;> simp_all <;> linarith

private theorem width_probe (u : Bool) (a g h d : ℝ) (hd : 0<d) (hg : 0≤g)
    (base : away a h d) (tip : away (a+(if u then g else -g)) h d) :
    probe (sectionWidth u a g) h d =
      (if a+(if u then g else -g)=h then d else 0)-(if a=h then d else 0) := by
  have off {x : ℝ} (low : h-2*d≤x) (hi : x≤h+2*d) (notH : x≠h) : x≠a := by
    rcases base with l|rfl|r
    · linarith
    · exact notH
    · linarith
  rw [←probe_ramp _ _ _ hd tip,←probe_ramp _ _ _ hd base]
  have step := probe_step a h d hd base
  simp only [probe] at step ⊢
  rw [width_ramps u hg (off (by linarith) (by linarith) (by linarith)),
    width_ramps u hg (off (by linarith) (by linarith) (by linarith)),
    width_ramps u hg (off (by linarith) (by linarith) (by linarith)),
    width_ramps u hg (off (by linarith) (by linarith) (by linarith))]
  linear_combination (if u then g else -g)*step

/-- One-sided slopes count every base with weight -1 and every apex with weight +1,
independently of orientation. -/
theorem slope_balance_of_regular_sum {n : ℕ} (up : Fin n → Bool) (a g : Fin n → ℝ)
    (hg : ∀ v, 0≤g v) {E : Set ℝ} (hE : E.Finite)
    (sum : ∀ x,x∉E → ∑ i, sectionWidth (up i) (a i) (g i) x=sectionWidth true 0 1 x)
    (h : ℝ) :
    (∑ i,if a i+(if up i then g i else -g i)=h then (1:ℝ) else 0)-
      (∑ i,if a i=h then (1:ℝ) else 0) = (if 1=h then 1 else 0)-(if 0=h then 1 else 0) := by
  classical
  let b i := a i+(if up i then g i else -g i)
  let K := E ∪ range a ∪ range b ∪ {0,1}
  have fin : K.Finite := ((hE.union (finite_range a)).union (finite_range b)).union (by simp)
  have op := (fin.sdiff (t:={h})).isClosed.isOpen_compl
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp op h (by simp)
  let d := δ/3
  have hd : 0<d := by dsimp [d]; linarith
  have protect {y : ℝ} (low : h-2*d≤y) (hi : y≤h+2*d) (ne : y≠h) : y∉K := by
    have pr : y∈Metric.ball h δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [d] at low hi
      constructor <;> linarith
    exact fun hy => ball pr ⟨hy,by simpa using ne⟩
  have far (y) (hy : y∈K) : away y h d := by
    by_contra! notfar
    simp only [away,not_or,not_lt] at notfar
    exact protect notfar.1 notfar.2.2 notfar.2.1 hy
  have avoid {x : ℝ} (lo : h-2*d≤x) (hi : x≤h+2*d) (ne : x≠h) : x∉E := by
    exact fun he => protect lo hi ne (Or.inl (Or.inl (Or.inl he)))
  have combine : ∑ i,probe (sectionWidth (up i) (a i) (g i)) h d = probe (sectionWidth true 0 1) h d := by
    simp only [probe,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [sum _ (avoid (by linarith) (by linarith) (by linarith)),
      sum _ (avoid (by linarith) (by linarith) (by linarith)),
      sum _ (avoid (by linarith) (by linarith) (by linarith)),
      sum _ (avoid (by linarith) (by linarith) (by linarith))]
  have piece (i) := width_probe (up i) (a i) (g i) h d hd (hg i)
    (far _ (Or.inl (Or.inl (Or.inr (mem_range_self i))))) (far _ (Or.inl (Or.inr (mem_range_self (f:=b) i))))
  have outer := width_probe true 0 1 h d hd (by norm_num) (far _ (by simp [K])) (far _ (by simp [K]))
  simp_rw [piece,outer,Finset.sum_sub_distrib] at combine
  have scale (c : Prop) [Decidable c] : (if c then d else 0) = d*(if c then 1 else 0) := by split <;> simp
  simp only [if_true,zero_add] at combine
  simp_rw [scale,←Finset.mul_sum,←mul_sub] at combine
  exact mul_left_cancel₀ hd.ne' combine

end TriLower
