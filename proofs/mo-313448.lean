import OMAStatements.S_mo_313448
import Mathlib

/-!
Over the one-element group, a character is just a torsion point `v` of the circle, so the
space `Chars` is a countable Hausdorff space.  If it were locally compact it would be a Baire
space, so the countable cover by singletons would have a singleton with nonempty interior, that
is, an isolated point.  But `v + 1/(n+2)` are torsion points converging to `v`, and the
corresponding constant maps converge to the given character, so no point is isolated.
-/

namespace OMA.S_mo_313448.Proof

open OMA.S_mo_313448

theorem val_eq_const (c : Chars) : c.val = ContinuousMap.const Unit (c.val ()) := by
  ext u
  cases u
  rfl

theorem torsion_val (c : Chars) : c.val () ∈ AddCommGroup.torsion Torus := by
  have h := c.2 () ()
  have e : c.val (() + ()) - c.val () - c.val () = -(c.val ()) := by
    show c.val () - c.val () - c.val () = _
    abel
  rw [e] at h
  simpa using (AddCommGroup.torsion Torus).neg_mem h

theorem mk_mem (w : Torus) (hw : w ∈ AddCommGroup.torsion Torus) :
    ∀ a b : Unit, (ContinuousMap.const Unit w) (a + b) - (ContinuousMap.const Unit w) a
      - (ContinuousMap.const Unit w) b ∈ AddCommGroup.torsion Torus := by
  intro a b
  simp only [ContinuousMap.const_apply]
  have e : w - w - w = -w := by abel
  rw [e]
  exact (AddCommGroup.torsion Torus).neg_mem hw

theorem small_torsion (n : ℕ) :
    (((1 : ℝ) / (n + 2) : ℝ) : Torus) ∈ AddCommGroup.torsion Torus := by
  show IsOfFinAddOrder _
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n + 2, by omega, ?_⟩
  show (n + 2) • (QuotientAddGroup.mk ((1 : ℝ) / ((n : ℝ) + 2)) :
    ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) = 0
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨1, ?_⟩
  rw [one_smul, nsmul_eq_mul]
  push_cast
  field_simp

theorem small_ne (n : ℕ) : (((1 : ℝ) / (n + 2) : ℝ) : Torus) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, mul_one] at hk
  have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have h2 : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [← hk] at h1 h2
  have h3 : (0 : ℤ) < k := by exact_mod_cast h1
  have h4 : k < (1 : ℤ) := by exact_mod_cast h2
  omega

theorem tendsto_small :
    Filter.Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 2) : ℝ) : Torus)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := this
    have h3 := h2.comp (Filter.tendsto_add_atTop_nat 1)
    refine h3.congr ?_
    intro n
    simp only [Function.comp_apply]
    push_cast
    ring
  have hc : Continuous (fun x : ℝ => (x : Torus)) := AddCircle.continuous_mk' 1
  have := (hc.tendsto 0).comp h
  simpa [Function.comp_def] using this

theorem countable_chars : Countable Chars := by
  let g : ℕ × ℕ → Torus := fun k => (((k.1 : ℝ) / k.2 * 1 : ℝ) : Torus)
  have hS : (Set.range g).Countable := Set.countable_range g
  have : Countable (Set.range g) := hS.to_subtype
  let φ : Chars → Set.range g := fun c => ⟨c.val (), by
    obtain ⟨m, _, _, he⟩ := AddCircle.exists_gcd_eq_one_of_isOfFinAddOrder (torsion_val c)
    exact ⟨(m, addOrderOf (c.val ())), he⟩⟩
  apply Function.Injective.countable (f := φ)
  intro c d h
  have h' : c.val () = d.val () := congrArg Subtype.val h
  apply Subtype.ext
  rw [val_eq_const c, val_eq_const d, h']

end OMA.S_mo_313448.Proof

open OMA.S_mo_313448 OMA.S_mo_313448.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_313448.main := by
  intro hlc
  haveI := countable_chars
  haveI : Nonempty Chars :=
    ⟨⟨ContinuousMap.const Unit 0, mk_mem 0 (AddCommGroup.torsion Torus).zero_mem⟩⟩
  obtain ⟨c, hc⟩ := nonempty_interior_of_iUnion_of_closed (X := Chars)
    (f := fun c : Chars => ({c} : Set Chars)) (fun c => isClosed_singleton)
    (by ext x; simp)
  have hopen : IsOpen ({c} : Set Chars) := by
    have hsub : interior ({c} : Set Chars) = {c} := by
      apply Set.Subset.antisymm interior_subset
      obtain ⟨y, hy⟩ := hc
      have hyc : y = c := Set.mem_singleton_iff.mp (interior_subset hy)
      rw [hyc] at hy
      exact Set.singleton_subset_iff.mpr hy
    rw [← hsub]
    exact isOpen_interior
  -- a sequence of other characters converging to `c`
  set v := c.val ()
  let w : ℕ → Torus := fun n => v + (((1 : ℝ) / (n + 2) : ℝ) : Torus)
  have hw : ∀ n, w n ∈ AddCommGroup.torsion Torus := fun n =>
    (AddCommGroup.torsion Torus).add_mem (torsion_val c) (small_torsion n)
  let cs : ℕ → Chars := fun n => ⟨ContinuousMap.const Unit (w n), mk_mem _ (hw n)⟩
  have hlim : Filter.Tendsto cs Filter.atTop (nhds c) := by
    rw [tendsto_subtype_rng]
    have h1 : Filter.Tendsto w Filter.atTop (nhds v) := by
      have := (tendsto_small.const_add v)
      rw [add_zero] at this
      exact this
    have h2 := ((ContinuousMap.continuous_const' (X := Unit) (Y := Torus)).tendsto v).comp h1
    rw [val_eq_const c]
    exact h2
  have hev : ∀ᶠ n in Filter.atTop, cs n ∈ ({c} : Set Chars) := hlim (hopen.mem_nhds rfl)
  obtain ⟨n, hn⟩ := hev.exists
  have hn' : cs n = c := hn
  have h3 : w n = v := by
    have := congrArg (fun d : Chars => d.val ()) hn'
    simpa [cs] using this
  apply small_ne n
  have : v + (((1 : ℝ) / (n + 2) : ℝ) : Torus) = v + 0 := by rw [add_zero]; exact h3
  exact add_left_cancel this
