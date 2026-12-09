import OMAStatements.S_mo_267367

open OMA.S_mo_267367

namespace Aux267367

open LinearMap

section Gen

variable (K V : Type) [Field K] [AddCommGroup V] [Module K V]

def Rsub : Subring (Module.End K V) where
  carrier := {f | ∃ c : K, (f - algebraMap K (Module.End K V) c).HasFiniteRange}
  mul_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    have key : f * g - algebraMap K (Module.End K V) (c * d) =
        algebraMap K (Module.End K V) c * (g - algebraMap K (Module.End K V) d) +
        (f - algebraMap K (Module.End K V) c) * algebraMap K (Module.End K V) d +
        (f - algebraMap K (Module.End K V) c) * (g - algebraMap K (Module.End K V) d) := by
      rw [map_mul]; noncomm_ring
    rw [key]
    simp only [Module.End.mul_eq_comp]
    exact ((hd.comp_left _).add (hc.comp_right _)).add (hd.comp_left _)
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    have key : f + g - algebraMap K (Module.End K V) (c + d) =
        (f - algebraMap K (Module.End K V) c) + (g - algebraMap K (Module.End K V) d) := by
      rw [map_add]; abel
    rw [key]; exact hc.add hd
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro f ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    have key : -f - algebraMap K (Module.End K V) (-c) =
        -(f - algebraMap K (Module.End K V) c) := by
      rw [map_neg]; abel
    rw [key]; exact hc.neg

lemma hfr_smulRight (φ : V →ₗ[K] K) (u : V) : (φ.smulRight u).HasFiniteRange := by
  have h : φ.smulRight u = (LinearMap.toSpanSingleton K V u) ∘ₗ φ :=
    LinearMap.ext fun y => by simp
  rw [h]
  exact LinearMap.HasFiniteRange.comp_right
    (LinearMap.HasFiniteRange.of_finite_dom) φ

def rk (φ : V →ₗ[K] K) (u : V) : Rsub K V :=
  ⟨φ.smulRight u, 0, by simpa using hfr_smulRight K V φ u⟩

lemma rk_apply (φ : V →ₗ[K] K) (u y : V) : (rk K V φ u).1 y = φ y • u := rfl

lemma exists_dual_one {w : V} (hw : w ≠ 0) : ∃ φ : V →ₗ[K] K, φ w = 1 :=
  Module.Projective.exists_dual_eq_one K hw

lemma rsub_prime (a b : Rsub K V) (h : ∀ x : Rsub K V, a * x * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  have hb' : ∃ v, b.1 v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb (Subtype.ext (LinearMap.ext fun v => by simpa using hcon v))
  have ha' : ∃ u, a.1 u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha (Subtype.ext (LinearMap.ext fun v => by simpa using hcon v))
  obtain ⟨v, hv⟩ := hb'
  obtain ⟨u, hu⟩ := ha'
  obtain ⟨φ, hφ⟩ := exists_dual_one K V hv
  have := congrArg (fun r : Rsub K V => r.1 v) (h (rk K V φ u))
  simp [rk_apply, hφ] at this
  exact hu this


def Nsub : Submodule (Rsub K V)ᵐᵒᵖ (Rsub K V) where
  carrier := {h | h.1.HasFiniteRange}
  add_mem' := fun ha hb => LinearMap.HasFiniteRange.add ha hb
  zero_mem' := LinearMap.HasFiniteRange.zero
  smul_mem' := by
    intro s h hh
    have e : (s • h).1 = h.1 ∘ₗ s.unop.1 := rfl
    show (s • h).1.HasFiniteRange
    rw [e]
    exact hh.comp_right _

def Asub (b : V) : Submodule (Rsub K V)ᵐᵒᵖ (Rsub K V) where
  carrier := {h | ∀ x, h.1 x ∈ Submodule.span K {b}}
  add_mem' := fun ha hb x => Submodule.add_mem _ (ha x) (hb x)
  zero_mem' := fun _ => Submodule.zero_mem _
  smul_mem' := fun s _ hh x => hh (s.unop.1 x)

lemma rk_mem_A (φ : V →ₗ[K] K) (b : V) : rk K V φ b ∈ Asub K V b :=
  fun _ => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)

lemma isAtom_Asub {b : V} (hb : b ≠ 0) : IsAtom (Asub K V b) := by
  refine ⟨?_, ?_⟩
  · intro h0
    obtain ⟨φ, hφ⟩ := exists_dual_one K V hb
    have hmem : rk K V φ b ∈ Asub K V b := rk_mem_A K V φ b
    rw [h0] at hmem
    have h1 := (Submodule.mem_bot _).1 hmem
    have h2 := congrArg (fun r : Rsub K V => r.1 b) h1
    simp [rk_apply, hφ] at h2
    exact hb h2
  · intro J hJ
    by_contra hJ0
    obtain ⟨h, hhJ, hh0⟩ := (Submodule.ne_bot_iff J).1 hJ0
    have hhA : h ∈ Asub K V b := hJ.le hhJ
    have hx : ∃ x0, h.1 x0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hh0 (Subtype.ext (LinearMap.ext fun v => by simpa using hcon v))
    obtain ⟨x0, hx0⟩ := hx
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hhA x0)
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ht
      exact hx0 ht.symm
    obtain ⟨φ0, hφ0⟩ := exists_dual_one K V hb
    have hAJ : Asub K V b ≤ J := by
      intro g hg
      have hg' : g = h * rk K V (φ0 ∘ₗ g.1) (t⁻¹ • x0) := by
        apply Subtype.ext
        apply LinearMap.ext
        intro y
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hg y)
        have e : h.1 (φ0 (g.1 y) • t⁻¹ • x0) = φ0 (g.1 y) • b := by
          rw [map_smul, map_smul, ← ht, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
        show g.1 y = h.1 (φ0 (g.1 y) • t⁻¹ • x0)
        rw [e, ← hs]
        simp [hφ0]
      have e2 : MulOpposite.op (rk K V (φ0 ∘ₗ g.1) (t⁻¹ • x0)) • h =
          h * rk K V (φ0 ∘ₗ g.1) (t⁻¹ • x0) := rfl
      rw [hg', ← e2]
      exact J.smul_mem _ hhJ
    exact hJ.not_ge hAJ

lemma atom_le_N {I : Submodule (Rsub K V)ᵐᵒᵖ (Rsub K V)} (hI : IsAtom I) : I ≤ Nsub K V := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact (Nsub K V).zero_mem
  have hu : ∃ u, x.1 u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (Subtype.ext (LinearMap.ext fun v => by simpa using hcon v))
  obtain ⟨u, hu⟩ := hu
  have hu0 : u ≠ 0 := fun h => hu (by simp [h])
  obtain ⟨φ, hφ⟩ := exists_dual_one K V hu0
  have hxe : x * rk K V φ u ≠ 0 := by
    intro h
    have := congrArg (fun r : Rsub K V => r.1 u) h
    simp [rk_apply, hφ] at this
    exact hu this
  have hxeI : x * rk K V φ u = MulOpposite.op (rk K V φ u) • x := rfl
  have hJI : Submodule.span (Rsub K V)ᵐᵒᵖ {x * rk K V φ u} ≤ I := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    show x * rk K V φ u ∈ I
    rw [hxeI]
    exact I.smul_mem _ hx
  have hJbot : Submodule.span (Rsub K V)ᵐᵒᵖ {x * rk K V φ u} ≠ ⊥ := by
    intro h
    apply hxe
    have : x * rk K V φ u ∈ Submodule.span (Rsub K V)ᵐᵒᵖ {x * rk K V φ u} :=
      Submodule.subset_span rfl
    rw [h] at this
    exact (Submodule.mem_bot _).1 this
  have hJeq : Submodule.span (Rsub K V)ᵐᵒᵖ {x * rk K V φ u} = I := by
    rcases hI.le_iff.1 hJI with h | h
    · exact absurd h hJbot
    · exact h
  have hxJ : x ∈ Submodule.span (Rsub K V)ᵐᵒᵖ {x * rk K V φ u} := by
    rw [hJeq]; exact hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxJ
  have hxe' : (x * rk K V φ u).1.HasFiniteRange :=
    (hfr_smulRight K V φ u).comp_left x.1
  have e : (a • (x * rk K V φ u)).1 = (x * rk K V φ u).1 ∘ₗ a.unop.1 := rfl
  show x.1.HasFiniteRange
  rw [← ha, e]
  exact hxe'.comp_right _

lemma N_le_S [Nontrivial V] (f : Rsub K V) (hf : f ∈ Nsub K V) :
    f ∈ sSup {I : Submodule (Rsub K V)ᵐᵒᵖ (Rsub K V) | IsAtom I} := by
  have hfin : FiniteDimensional K (LinearMap.range f.1) := Module.Finite.iff_fg.2 hf
  let b := Module.finBasis K (LinearMap.range f.1)
  have hsum : f = ∑ i, rk K V ((b.coord i) ∘ₗ f.1.rangeRestrict) (b i : V) := by
    apply Subtype.ext
    have h1 : ((∑ i, rk K V ((b.coord i) ∘ₗ f.1.rangeRestrict) (b i : V) : Rsub K V) :
        Module.End K V) = ∑ i, (rk K V ((b.coord i) ∘ₗ f.1.rangeRestrict) (b i : V)).1 :=
      map_sum (Rsub K V).subtype _ _
    rw [h1]
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    simp only [rk_apply]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨f.1 y, LinearMap.mem_range_self _ y⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hne : (b i : V) ≠ 0 := fun h => b.ne_zero i (Subtype.ext h)
  have hat : Asub K V (b i : V) ∈ {I : Submodule (Rsub K V)ᵐᵒᵖ (Rsub K V) | IsAtom I} :=
    isAtom_Asub K V hne
  exact (le_sSup hat) (rk_mem_A K V _ _)

lemma S_le_N : sSup {I : Submodule (Rsub K V)ᵐᵒᵖ (Rsub K V) | IsAtom I} ≤ Nsub K V :=
  sSup_le fun _ hI => atom_le_N K V hI

lemma boolean_mem (hK : ∀ c : K, c * c = c) (r : Rsub K V) : r * r - r ∈ Nsub K V := by
  obtain ⟨c, hn⟩ := r.2
  set n := r.1 - algebraMap K (Module.End K V) c with hn'
  have hr : r.1 = n + algebraMap K (Module.End K V) c := by simp [hn']
  have h0 : algebraMap K (Module.End K V) c * algebraMap K (Module.End K V) c -
      algebraMap K (Module.End K V) c = 0 := by
    rw [← map_mul, hK c, sub_self]
  have key : r.1 * r.1 - r.1 = n * n + n * algebraMap K (Module.End K V) c +
      algebraMap K (Module.End K V) c * n - n := by
    have : r.1 * r.1 - r.1 = (n * n + n * algebraMap K (Module.End K V) c +
      algebraMap K (Module.End K V) c * n - n) + (algebraMap K (Module.End K V) c *
        algebraMap K (Module.End K V) c - algebraMap K (Module.End K V) c) := by
      rw [hr]; noncomm_ring
    rw [this, h0, add_zero]
  show (r * r - r).1.HasFiniteRange
  have e : (r * r - r).1 = r.1 * r.1 - r.1 := rfl
  rw [e, key]
  simp only [Module.End.mul_eq_comp]
  exact ((((hn.comp_left _).add (hn.comp_right _)).add (hn.comp_left _)).sub hn)

end Gen

end Aux267367

open Aux267367 in
theorem OMA.solution : type_of% @OMA.S_mo_267367.main := by
  have hV : ¬ Module.Finite (ZMod 2) (ℕ →₀ ZMod 2) := by
    rw [Module.finite_finsupp_self_iff]
    rintro (h | h)
    · exact (not_subsingleton (ZMod 2)) h
    · exact not_finite ℕ
  have hK : ∀ c : ZMod 2, c * c = c := by decide
  have hb : (Finsupp.single 0 1 : ℕ →₀ ZMod 2) ≠ 0 := by
    intro h
    have := congrArg (fun f : ℕ →₀ ZMod 2 => f 0) h
    simp at this
  have hSN : sSup {I : Submodule (Rsub (ZMod 2) (ℕ →₀ ZMod 2))ᵐᵒᵖ (Rsub (ZMod 2) (ℕ →₀ ZMod 2)) |
      IsAtom I} = Nsub (ZMod 2) (ℕ →₀ ZMod 2) :=
    le_antisymm (S_le_N _ _) (fun f hf => N_le_S _ _ f hf)
  refine ⟨Rsub (ZMod 2) (ℕ →₀ ZMod 2), inferInstance, rsub_prime _ _, ?_, ?_, ?_, ?_⟩
  · rw [hSN]
    intro h
    have hat := isAtom_Asub (ZMod 2) (ℕ →₀ ZMod 2) hb
    have hle : Asub (ZMod 2) (ℕ →₀ ZMod 2) (Finsupp.single 0 1) ≤ ⊥ := by
      rw [← h, ← hSN]
      exact le_sSup hat
    exact hat.1 (le_bot_iff.1 hle)
  · rw [hSN]
    intro h
    have h1 : (1 : Rsub (ZMod 2) (ℕ →₀ ZMod 2)) ∈ Nsub (ZMod 2) (ℕ →₀ ZMod 2) := by
      rw [h]; exact Submodule.mem_top
    have h2 : (1 : Module.End (ZMod 2) (ℕ →₀ ZMod 2)).HasFiniteRange := h1
    have h3 : LinearMap.range (1 : Module.End (ZMod 2) (ℕ →₀ ZMod 2)) = ⊤ := by
      rw [Module.End.one_eq_id]; exact LinearMap.range_id
    unfold LinearMap.HasFiniteRange at h2
    rw [h3] at h2
    exact hV (Module.finite_def.2 h2)
  · intro r s hs
    rw [hSN] at hs ⊢
    show (r * s).1.HasFiniteRange
    have e : (r * s).1 = r.1 ∘ₗ s.1 := rfl
    rw [e]
    exact (show s.1.HasFiniteRange from hs).comp_left _
  · intro r
    rw [hSN]
    exact boolean_mem _ _ hK r
