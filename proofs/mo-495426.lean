import OMAStatements.S_mo_495426

namespace OMA.S_mo_495426
lemma finrank_V (k : ℕ) : Module.finrank ℝ (V k) = 2 * k + 1 := by
  simp [V, Module.finrank_prod, Module.finrank_pi]
  omega
end OMA.S_mo_495426

namespace OMA.S_mo_495426
lemma fanDistance_eq (k : ℕ) (q : V k) (j : Fin 1 ⊕ Fin k ⊕ Fin k) :
    fanDistance q j = pairDistance q (fanEdges j).1 (fanEdges j).2 := by
  rfl
end OMA.S_mo_495426

namespace OMA.S_mo_495426

lemma derivative_dimensions {k m : ℕ} (e : Fin m → Vertex k × Vertex k) (q : V k) :
    (Function.Injective (fderiv ℝ (measures e) q) → 2*k+1 ≤ m) ∧
    (Function.Surjective (fderiv ℝ (measures e) q) → m ≤ 2*k+1) := by
  constructor
  · intro h
    simpa only [finrank_V, Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ (measures e) q).toLinearMap) h
  · intro h
    simpa only [finrank_V, Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ (measures e) q).toLinearMap) h

end OMA.S_mo_495426

namespace OMA.S_mo_495426
def fanSource {k : ℕ} (q : V k) : Set (V k) :=
  {r | 0 < r.1 ∧ ∀ i, 0 < q.2.2 i * r.2.2 i}
end OMA.S_mo_495426

namespace OMA.S_mo_495426
def fanTarget (k : ℕ) : Set (V k) :=
  {p | 0 < p.1 ∧ ∀ i, (p.2.1 i + p.1 - p.2.2 i)^2 < 4 * p.1 * p.2.1 i}
end OMA.S_mo_495426

namespace OMA.S_mo_495426
lemma fanSource_open {k : ℕ} (q : V k) : IsOpen (fanSource q) := by
  change IsOpen ({r : V k | 0 < r.1} ∩ {r : V k | ∀ i, 0 < q.2.2 i * r.2.2 i})
  apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
  rw [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt <;> fun_prop
end OMA.S_mo_495426

namespace OMA.S_mo_495426
lemma fanTarget_open (k : ℕ) : IsOpen (fanTarget k) := by
  change IsOpen ({p : V k | 0 < p.1} ∩ {p : V k | ∀ i, (p.2.1 i + p.1 - p.2.2 i)^2 < 4 * p.1 * p.2.1 i})
  apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
  rw [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt <;> fun_prop
end OMA.S_mo_495426

namespace OMA.S_mo_495426
lemma mem_fanSource {k : ℕ} (q : V k) (ha : 0 < q.1) (hy : ∀ i, q.2.2 i ≠ 0) : q ∈ fanSource q :=
  ⟨ha, fun i => mul_self_pos.mpr (hy i)⟩
end OMA.S_mo_495426

namespace OMA.S_mo_495426
lemma fan_maps {k : ℕ} (q : V k) : Set.MapsTo fan (fanSource q) (fanTarget k) := by
  intro r hr
  obtain ⟨ha, hy⟩ := hr
  refine ⟨sq_pos_of_pos ha, ?_⟩
  intro i
  have hn : r.2.2 i ≠ 0 := by
    intro h
    simpa [h] using hy i
  have hpos := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hn)
  dsimp [fan]
  nlinarith only [hpos]
end OMA.S_mo_495426

namespace OMA.S_mo_495426
lemma scalar_unique (a z x y u v : ℝ) (ha : 0 < a) (hy : 0 < z*y) (hv : 0 < z*v)
    (hb : x^2+y^2 = u^2+v^2) (hc : (x-a)^2+y^2 = (u-a)^2+v^2) : x = u ∧ y = v := by
  have hm : a*(x-u) = 0 := by nlinarith only [hb,hc]
  have hx := (mul_eq_zero.mp hm).resolve_left ha.ne'
  have he : x = u := sub_eq_zero.mp hx
  subst u
  have hm' : (y-v)*(y+v)=0 := by nlinarith only [hb]
  rcases mul_eq_zero.mp hm' with h | h
  · exact ⟨rfl, sub_eq_zero.mp h⟩
  · have hg : z*(y+v) = 0 := by rw [h,mul_zero]
    nlinarith only [hy,hv,hg]
end OMA.S_mo_495426

namespace OMA.S_mo_495426
lemma fan_injOn {k : ℕ} (q : V k) : Set.InjOn fan (fanSource q) := by
  intro p hp r hr he
  obtain ⟨ap, yp⟩ := hp
  obtain ⟨ar, yr⟩ := hr
  have hs : p.1 ^ 2 = r.1 ^ 2 := congrArg Prod.fst he
  have hbase : p.1 = r.1 := by nlinarith only [ap, ar, hs, sq_nonneg (p.1-r.1)]
  have hxy (i : Fin k) : p.2.1 i = r.2.1 i ∧ p.2.2 i = r.2.2 i := by
    apply scalar_unique (p.1) (q.2.2 i) _ _ _ _ ap (yp i) (yr i)
    · exact congrArg (fun s : V k => s.2.1 i) he
    · have h := congrArg (fun s : V k => s.2.2 i) he
      dsimp [fan] at h
      simpa only [hbase] using h
  exact Prod.ext hbase (Prod.ext (funext fun i => (hxy i).1) (funext fun i => (hxy i).2))
end OMA.S_mo_495426

namespace OMA.S_mo_495426
lemma fan_surj_lift {k : ℕ} (q : V k) (hy : ∀ i, q.2.2 i ≠ 0)
    (recon : ∀ t b c z : ℝ, 0 < t → (b+t-c)^2 < 4*t*b → z ≠ 0 →
      ∃ x y : ℝ, 0 < z*y ∧ x^2+y^2=b ∧ (x-Real.sqrt t)^2+y^2=c) :
    Set.SurjOn fan (fanSource q) (fanTarget k) := by
  intro p hp
  obtain ⟨ht, h⟩ := hp
  have hex (i : Fin k) := recon p.1 (p.2.1 i) (p.2.2 i) (q.2.2 i) ht (h i) (hy i)
  choose x y hxy using hex
  refine ⟨(Real.sqrt p.1, x, y), ⟨Real.sqrt_pos.2 ht, fun i => (hxy i).1⟩, ?_⟩
  exact Prod.ext (Real.sq_sqrt ht.le) (Prod.ext (funext fun i => (hxy i).2.1) (funext fun i => (hxy i).2.2))
end OMA.S_mo_495426

namespace OMA.S_mo_495426

lemma scalar_reconstruct {t b c z : ℝ} (ht : 0 < t)
    (hineq : (b + t - c)^2 < 4*t*b) (hz : z ≠ 0) :
    ∃ x y : ℝ, 0 < z*y ∧ x^2 + y^2 = b ∧ (x - Real.sqrt t)^2 + y^2 = c := by
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs : (Real.sqrt t)^2 = t := Real.sq_sqrt (le_of_lt ht)
  let x : ℝ := (b + t - c) / (2 * Real.sqrt t)
  have hden : 0 < (2 * Real.sqrt t)^2 := by positivity
  have hx : x^2 < b := by
    dsimp [x]
    rw [div_pow]
    apply (div_lt_iff₀ hden).2
    nlinarith [hineq, hs]
  let y : ℝ := if 0 < z then Real.sqrt (b - x^2) else -Real.sqrt (b - x^2)
  have hy0 : 0 < Real.sqrt (b - x^2) := Real.sqrt_pos.2 (by linarith)
  have hzy : 0 < z*y := by
    by_cases hp : 0 < z
    · dsimp [y]
      rw [if_pos hp]
      exact mul_pos hp hy0
    · have hn : z < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      dsimp [y]
      rw [if_neg hp]
      exact mul_pos_of_neg_of_neg hn (neg_lt_zero.mpr hy0)
  have hy : y^2 = b - x^2 := by
    dsimp [y]
    split_ifs <;> simp [Real.sq_sqrt (sub_nonneg.mpr hx.le)]
  have hrel : 2*x*Real.sqrt t = b + t - c := by
    dsimp [x]
    field_simp
  refine ⟨x, y, hzy, ?_, ?_⟩
  · nlinarith [hy]
  · nlinarith [hy, hs, hrel]

end OMA.S_mo_495426

open OMA.S_mo_495426 in
theorem OMA.solution : type_of% @OMA.S_mo_495426.main := by
  intro k q _ ha hy
  have hq := mem_fanSource q ha hy
  refine ⟨finrank_V k, ?_, fanDistance_eq k q, fun m e => derivative_dimensions e q⟩
  refine ⟨fanSource q, fanTarget k, fanSource_open q, fanTarget_open k, hq, fan_maps q hq, fan_maps q, fan_injOn q, ?_⟩
  exact fan_surj_lift q hy (fun _ _ _ _ => scalar_reconstruct)
