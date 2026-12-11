import OMAStatements.S_mo_450079
import Mathlib.NumberTheory.Zsqrtd.Basic

-- Reduction mo-450079.R1 of Are there free and discrete subgroups of $\mathrm{SL}_2(\mathbb{R}) \times \mathrm{SL}_2(\mathbb{R})$ that are not Schottky on any factor?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_450079_R1

open Filter Topology OMA.S_mo_450079

private theorem int_eq_of_abs_sub_lt_one {x y : ℤ}
    (h : |(x : ℝ) - (y : ℝ)| < 1) : x = y := by
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  have lo' : -1 < x - y := by exact_mod_cast lo
  have hi' : x - y < 1 := by exact_mod_cast hi
  omega

private theorem quadratic_range_discrete {d : ℤ} (c : ℝ) (hc : 0 < c)
    (r s : ℤ√d →+* ℝ)
    (hsum : ∀ a, r a + s a = 2 * (a.re : ℝ))
    (hdif : ∀ a, r a - s a = 2 * c * (a.im : ℝ))
    (A : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ℤ√d))) :
    let f := ((Matrix.SpecialLinearGroup.map r).prod (Matrix.SpecialLinearGroup.map s)).comp A.subtype
    Function.Injective f ∧ DiscreteTopology f.range := by
  let f := ((Matrix.SpecialLinearGroup.map r).prod (Matrix.SpecialLinearGroup.map s)).comp A.subtype
  change Function.Injective f ∧ DiscreteTopology f.range
  let xcoord (z : SL2 × SL2) (i j : Fin 2) : ℝ :=
    ((z.1 : Matrix (Fin 2) (Fin 2) ℝ) i j + (z.2 : Matrix (Fin 2) (Fin 2) ℝ) i j) / 2
  let ycoord (z : SL2 × SL2) (i j : Fin 2) : ℝ :=
    ((z.1 : Matrix (Fin 2) (Fin 2) ℝ) i j - (z.2 : Matrix (Fin 2) (Fin 2) ℝ) i j) / (2 * c)
  have hx (a : A) (i j : Fin 2) : xcoord (f a) i j =
      (((a.val : Matrix (Fin 2) (Fin 2) (ℤ√d)) i j).re : ℝ) := by
    change (r _ + s _) / 2 = _
    rw [hsum]
    ring
    rfl
  have hy (a : A) (i j : Fin 2) : ycoord (f a) i j =
      (((a.val : Matrix (Fin 2) (Fin 2) (ℤ√d)) i j).im : ℝ) := by
    change (r _ - s _) / (2 * c) = _
    rw [hdif, mul_comm (2 * c), mul_div_cancel_right₀ _ (by positivity)]
    rfl
  have hsep (a b : A)
      (hn : ∀ i j, |xcoord (f a) i j - xcoord (f b) i j| < 1 ∧
        |ycoord (f a) i j - ycoord (f b) i j| < 1) : a = b := by
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    obtain ⟨h₁, h₂⟩ := hn i j
    rw [hx, hx] at h₁
    rw [hy, hy] at h₂
    exact Zsqrtd.ext (int_eq_of_abs_sub_lt_one h₁) (int_eq_of_abs_sub_lt_one h₂)
  refine ⟨fun a b hab => hsep a b (by simp [hab]), ?_⟩
  have hval : Continuous (fun z : SL2 => (z : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_induced_dom
  have hentry (i j : Fin 2) : Continuous (fun z : SL2 => (z : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
    (continuous_apply_apply i j).comp hval
  have hcx (i j : Fin 2) : Continuous (fun z : f.range => xcoord z.val i j) :=
    (((hentry i j).comp continuous_fst).add ((hentry i j).comp continuous_snd)).div_const _
      |>.comp continuous_subtype_val
  have hcy (i j : Fin 2) : Continuous (fun z : f.range => ycoord z.val i j) :=
    (((hentry i j).comp continuous_fst).sub ((hentry i j).comp continuous_snd)).div_const _
      |>.comp continuous_subtype_val
  refine discreteTopology_iff_isOpen_singleton.mpr fun z => isOpen_iff_mem_nhds.mpr ?_
  intro y hyz
  have hn : ∀ᶠ b : f.range in 𝓝 y, ∀ i j : Fin 2,
      |xcoord b.val i j - xcoord y.val i j| < 1 ∧ |ycoord b.val i j - ycoord y.val i j| < 1 := by
    refine Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => ?_))
    have hx' : ∀ᶠ b : f.range in 𝓝 y, |xcoord b.val i j - xcoord y.val i j| < 1 :=
      (isOpen_lt ((hcx i j).sub continuous_const).abs continuous_const).mem_nhds
        (by simp [xcoord])
    have hy' : ∀ᶠ b : f.range in 𝓝 y, |ycoord b.val i j - ycoord y.val i j| < 1 :=
      (isOpen_lt ((hcy i j).sub continuous_const).abs continuous_const).mem_nhds
        (by simp [ycoord])
    exact hx'.and hy'
  filter_upwards [hn] with b hb
  have hyz' : y = z := Set.mem_singleton_iff.mp hyz
  rw [← hyz']
  apply Set.mem_singleton_iff.mpr
  obtain ⟨a, ha⟩ := b.property
  obtain ⟨a', ha'⟩ := y.property
  apply Subtype.ext
  rw [← ha, ← ha']
  congr 1
  apply hsep
  simpa only [ha, ha'] using hb

/-- A free subgroup over a quadratic integer ring with a compact infinite
cyclic orbit under each of its two real embeddings. -/
def H1 : Prop :=
  ∃ (d : ℤ) (c : ℝ) (r s : ℤ√d →+* ℝ)
      (A : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ℤ√d))),
    0 < c ∧ (∀ a, r a + s a = 2 * (a.re : ℝ)) ∧
      (∀ a, r a - s a = 2 * c * (a.im : ℝ)) ∧ IsFreeGroup A ∧
      (∀ t ∈ ({r, s} : Set (ℤ√d →+* ℝ)),
        ∃ a ∈ A, let x := Matrix.SpecialLinearGroup.map t a
          ¬ IsOfFinOrder x ∧ IsCompact (closure (Set.range fun n : ℤ => x ^ n)))

/-- An infinite cyclic subgroup with compact closure obstructs discreteness. -/
def H2 : Prop :=
  ∀ (B : Subgroup SL2) (x : SL2), x ∈ B → ¬ IsOfFinOrder x →
    IsCompact (closure (Set.range fun n : ℤ => x ^ n)) → ¬ DiscreteTopology B

theorem main : H1 → H2 → type_of% @OMA.S_mo_450079.main := by
  rintro ⟨d, c, r, s, A, hc, hs, hd, hfree, hcyc⟩ h2
  let f := ((Matrix.SpecialLinearGroup.map r).prod (Matrix.SpecialLinearGroup.map s)).comp A.subtype
  haveI : IsFreeGroup A := hfree
  obtain ⟨hinj, hdiscrete⟩ := quadratic_range_discrete c hc r s hs hd A
  refine ⟨f.range, IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinj), hdiscrete, ?_, ?_⟩
  · obtain ⟨a, ha, horder, hcompact⟩ := hcyc r (by simp)
    have hx : Matrix.SpecialLinearGroup.map r a ∈ f.range.map (MonoidHom.fst SL2 SL2) :=
      ⟨f ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    exact fun h => h2 _ _ hx horder hcompact h.2
  · obtain ⟨a, ha, horder, hcompact⟩ := hcyc s (by simp)
    have hx : Matrix.SpecialLinearGroup.map s a ∈ f.range.map (MonoidHom.snd SL2 SL2) :=
      ⟨f ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    exact fun h => h2 _ _ hx horder hcompact h.2

end OMA.R_mo_450079_R1
