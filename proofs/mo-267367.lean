import OMAStatements.S_mo_267367
import Mathlib

open OMA.S_mo_267367

/- Example (as in the comment by David Handelman): V = finitely supported sequences over the field
with two elements, and R = the ring of endomorphisms of the form f + c * 1 with c a scalar and f of
bounded range (all values supported below a fixed N, i.e. a finite-rank map with range in the first
N coordinates). R is prime (rank-one maps separate), the right ideals I_i of maps with range in the
line of e_i are minimal, every minimal right ideal consists of bounded-range maps, and every
bounded-range map is a finite sum of elements of the I_i. So the right socle is exactly the
bounded-range part: nonzero, proper (1 is not in it), and x * x - x lies in it for every x because
c * c = c for a scalar c of the two-element field. -/

abbrev HV := ℕ →₀ ZMod 2
abbrev HE := Module.End (ZMod 2) HV

def HB (f : HE) : Prop := ∃ N : ℕ, ∀ v : HV, ∀ j, N ≤ j → f v j = 0

lemma hb_zero : HB 0 := ⟨0, fun v j _ => by simp⟩

lemma hb_add {f g : HE} (hf : HB f) (hg : HB g) : HB (f + g) := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  exact ⟨max N M, fun v j hj => by
    simp [hN v j (le_of_max_le_left hj), hM v j (le_of_max_le_right hj)]⟩

lemma hb_smul (c : ZMod 2) {f : HE} (hf : HB f) : HB (c • f) := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun v j hj => by simp [hN v j hj]⟩

lemma hb_neg {f : HE} (hf : HB f) : HB (-f) := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun v j hj => by simp [hN v j hj]⟩

lemma hb_mulr (h : HE) {f : HE} (hf : HB f) : HB (f * h) := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun v j hj => by rw [Module.End.mul_apply]; exact hN _ j hj⟩

lemma hv_fin (u : HV) : ∃ N, ∀ j, N ≤ j → u j = 0 := by
  refine ⟨u.support.sup id + 1, fun j hj => ?_⟩
  by_contra h
  have h1 : j ∈ u.support := Finsupp.mem_support_iff.mpr h
  have h2 := Finset.le_sup (f := id) h1
  simp only [id] at h2
  omega

lemma hb_rank1 (φ : HV →ₗ[ZMod 2] ZMod 2) (u : HV) : HB (LinearMap.smulRight φ u) := by
  obtain ⟨N, hN⟩ := hv_fin u
  exact ⟨N, fun v j hj => by simp [hN j hj]⟩

lemma hexp (f g : HE) (c d : ZMod 2) :
    (f + c • 1) * (g + d • 1) = f * g + d • f + c • g + (c * d) • 1 := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
  module

def HRs : Subring HE where
  carrier := {x | ∃ (c : ZMod 2) (f : HE), HB f ∧ x = f + c • 1}
  mul_mem' := by
    rintro x y ⟨c, f, hf, rfl⟩ ⟨d, g, hg, rfl⟩
    refine ⟨c * d, f * g + d • f + c • g,
      hb_add (hb_add (hb_mulr _ hf) (hb_smul _ hf)) (hb_smul _ hg), hexp f g c d⟩
  one_mem' := ⟨1, 0, hb_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨c, f, hf, rfl⟩ ⟨d, g, hg, rfl⟩
    exact ⟨c + d, f + g, hb_add hf hg, by rw [add_smul]; abel⟩
  zero_mem' := ⟨0, 0, hb_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨c, f, hf, rfl⟩
    exact ⟨-c, -f, hb_neg hf, by module⟩

abbrev HR := ↥HRs

lemma hr_mem_of_hb {f : HE} (hf : HB f) : f ∈ HRs := ⟨0, f, hf, by simp⟩

lemma hz2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide

lemma hex_ne (x : HR) (hx : x ≠ 0) : ∃ w : HV, ∃ i : ℕ, (x : HE) w i ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply hx
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  ext i
  simpa using hc w i

lemma hr_prime (a b : HR) (h : ∀ r : HR, a * r * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨u, k, hu⟩ := hex_ne a hne.1
  obtain ⟨w, i, hi⟩ := hex_ne b hne.2
  let r : HR := ⟨LinearMap.smulRight (Finsupp.lapply i) u, hr_mem_of_hb (hb_rank1 _ _)⟩
  have h1 : ((a * r * b : HR) : HE) w k = (b : HE) w i * (a : HE) u k := by
    simp [r, Module.End.mul_apply]
  rw [h r, hz2 _ hi] at h1
  simp at h1
  exact hu h1.symm

def HF : Submodule HRᵐᵒᵖ HR where
  carrier := {x | HB (x : HE)}
  add_mem' := fun {x y} hx hy => by
    show HB ((x + y : HR) : HE)
    rw [AddMemClass.coe_add]; exact hb_add hx hy
  zero_mem' := by
    show HB ((0 : HR) : HE)
    rw [ZeroMemClass.coe_zero]; exact hb_zero
  smul_mem' := fun c x hx => by
    show HB ((c • x : HR) : HE)
    rw [MulOpposite.smul_eq_mul_unop, MulMemClass.coe_mul]; exact hb_mulr _ hx

def HI (i : ℕ) : Submodule HRᵐᵒᵖ HR where
  carrier := {x | ∀ v : HV, ∀ j, j ≠ i → (x : HE) v j = 0}
  add_mem' := fun {x y} hx hy v j hj => by
    rw [AddMemClass.coe_add, LinearMap.add_apply, Finsupp.add_apply, hx v j hj, hy v j hj, add_zero]
  zero_mem' := fun v j _ => by simp
  smul_mem' := fun c x hx v j hj => by
    rw [MulOpposite.smul_eq_mul_unop, MulMemClass.coe_mul, Module.End.mul_apply]
    exact hx _ j hj

lemma hI_atom (i : ℕ) : IsAtom (HI i) := by
  constructor
  · intro h
    let e : HR := ⟨LinearMap.smulRight (Finsupp.lapply i) (Finsupp.single i 1),
      hr_mem_of_hb (hb_rank1 _ _)⟩
    have he : e ∈ HI i := by
      intro v j hj
      simp [e, Ne.symm hj]
    rw [h] at he
    have h0 := congrArg (fun x : HR => (x : HE) (Finsupp.single i 1) i) ((Submodule.mem_bot _).mp he)
    simp [e] at h0
  · intro J hJ
    by_contra hne
    obtain ⟨g, hgJ, hg0⟩ := (Submodule.ne_bot_iff J).mp hne
    have hgI : g ∈ HI i := hJ.le hgJ
    obtain ⟨w, k, hk⟩ := hex_ne g hg0
    have hki : k = i := by
      by_contra hki
      exact hk (hgI w k hki)
    subst hki
    have hwi : (g : HE) w k = 1 := hz2 _ hk
    apply hJ.ne
    refine le_antisymm hJ.le ?_
    intro h hh
    let r : HR := ⟨LinearMap.smulRight (Finsupp.lapply k ∘ₗ (h : HE)) w,
      hr_mem_of_hb (hb_rank1 _ _)⟩
    have hr : h = MulOpposite.op r • g := by
      rw [op_smul_eq_mul]
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      ext j
      simp only [r, MulMemClass.coe_mul, Module.End.mul_apply, LinearMap.smulRight_apply,
        LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply, map_smul,
        Finsupp.smul_apply, smul_eq_mul]
      by_cases hj : j = k
      · subst hj; rw [hwi, mul_one]
      · rw [hh v j hj, hgI w j hj, mul_zero]
    rw [hr]
    exact J.smul_mem _ hgJ

lemma hatom_le (I : Submodule HRᵐᵒᵖ HR) (hI : IsAtom I) : I ≤ HF := by
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI.1
  obtain ⟨w, i, hw⟩ := hex_ne x hx0
  let r : HR := ⟨LinearMap.smulRight (Finsupp.lapply i) w, hr_mem_of_hb (hb_rank1 _ _)⟩
  have hyI : x * r ∈ I := by
    have := I.smul_mem (MulOpposite.op r) hxI
    rwa [op_smul_eq_mul] at this
  have hyv : ∀ v, ((x * r : HR) : HE) v = v i • (x : HE) w := by
    intro v
    simp [r, Module.End.mul_apply]
  have hy0 : x * r ≠ 0 := by
    intro h0
    apply hw
    have := (hyv (Finsupp.single i 1)).symm
    rw [h0] at this
    simpa using congrArg (fun z : HV => z i) this
  have hyF : x * r ∈ HF := by
    obtain ⟨N, hN⟩ := hv_fin ((x : HE) w)
    exact ⟨N, fun v j hj => by rw [hyv]; simp [hN j hj]⟩
  have hspan : Submodule.span HRᵐᵒᵖ {x * r} ≤ I :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hyI
  rcases hI.le_iff.mp hspan with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.mp h) hy0
  · rw [← h]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hyF

lemma soc_ne_bot : rightSocle HR ≠ ⊥ := by
  intro h
  have h1 : HI 0 ≤ rightSocle HR := le_sSup (hI_atom 0)
  rw [h] at h1
  exact (hI_atom 0).1 (le_bot_iff.mp h1)

lemma soc_le : rightSocle HR ≤ HF := sSup_le fun I hI => hatom_le I hI

lemma soc_ne_top : rightSocle HR ≠ ⊤ := by
  intro h
  have h1 : (1 : HR) ∈ HF := soc_le (h ▸ Submodule.mem_top)
  obtain ⟨N, hN⟩ := h1
  have := hN (Finsupp.single N 1) N le_rfl
  simp at this

lemma hb_mem_soc (y : HR) (hy : HB (y : HE)) : y ∈ rightSocle HR := by
  obtain ⟨N, hN⟩ := hy
  let g : ℕ → HR := fun i =>
    ⟨LinearMap.smulRight (Finsupp.lapply i ∘ₗ (y : HE)) (Finsupp.single i 1),
      hr_mem_of_hb (hb_rank1 _ _)⟩
  have hg : ∀ i, g i ∈ HI i := by
    intro i v j hj
    simp [g, Ne.symm hj]
  have hsum : y = ∑ i ∈ Finset.range N, g i := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    ext j
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, Finsupp.finsetSum_apply]
    simp only [g, LinearMap.smulRight_apply, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · rfl
    · exact hN v j (not_lt.mp hj)
  have hle : ∀ i, HI i ≤ rightSocle HR := fun i => le_sSup (hI_atom i)
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => hle i (hg i)

lemma hbool (x : HR) : x * x - x ∈ rightSocle HR := by
  apply hb_mem_soc
  obtain ⟨c, f, hf, hx⟩ := x.2
  have hc : c * c - c = 0 := by
    have : ∀ c : ZMod 2, c * c - c = 0 := by decide
    exact this c
  have key : ((x * x - x : HR) : HE) = f * f + (c + c - 1) • f + (c * c - c) • 1 := by
    rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hx, hexp]
    module
  rw [key, hc, zero_smul, add_zero]
  exact hb_add (hb_mulr _ hf) (hb_smul _ hf)

theorem OMA.solution : type_of% @OMA.S_mo_267367.main :=
  ⟨HR, inferInstance, hr_prime, soc_ne_bot, soc_ne_top, hbool⟩
