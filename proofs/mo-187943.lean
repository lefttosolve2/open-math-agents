import OMAStatements.S_mo_187943
import Mathlib.Tactic

open OMA.S_mo_187943

namespace OMA.P_mo_187943

abbrev Z (C : SeminormedChainComplex) (i : ℕ) :=
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  LinearMap.ker (C.d i)

abbrev q (C : SeminormedChainComplex) (i : ℕ) (x : Z C i) : Homology C (i + 1) :=
  Submodule.Quotient.mk x

noncomputable abbrev N (C : SeminormedChainComplex) (i : ℕ) := simplicialNorm C (i + 1)

abbrev vals (C : SeminormedChainComplex) (i : ℕ) (a : Homology C (i + 1)) : Set ℝ :=
  {r | ∃ x : Z C i, q C i x = a ∧ r = C.norm (i + 1) x.1}

lemma nonempty_vals (C : SeminormedChainComplex) (i : ℕ) (a : Homology C (i + 1)) :
    (vals C i a).Nonempty := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨_, x, rfl, rfl⟩

lemma lower {C : SeminormedChainComplex} {i : ℕ} {a : Homology C (i + 1)} {t : ℝ}
    (h : ∀ x : Z C i, q C i x = a → t ≤ C.norm (i + 1) x.1) : t ≤ N C i a :=
  le_csInf (nonempty_vals C i a) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma upper {C : SeminormedChainComplex} {i : ℕ} {a : Homology C (i + 1)}
    (x : Z C i) (hx : q C i x = a) : N C i a ≤ C.norm (i + 1) x.1 :=
  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact C.norm_nonneg _ _⟩
    (show C.norm (i + 1) x.1 ∈ vals C i a from ⟨x, hx, rfl⟩)

lemma near {C : SeminormedChainComplex} {i : ℕ} (a : Homology C (i + 1))
    {e : ℝ} (he : 0 < e) :
    ∃ x : Z C i, q C i x = a ∧ C.norm (i + 1) x.1 < N C i a + e := by
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt (nonempty_vals C i a)
    (lt_add_of_pos_right (N C i a) he)
  exact ⟨x, hx, h⟩

lemma eq_boundary (C : SeminormedChainComplex) (i : ℕ) (x y : Z C i) :
    letI := C.addCommGroup (i + 1)
    q C i x = q C i y ↔ ∃ b, C.d (i + 1) b = x.1 - y.1 := Submodule.Quotient.eq _

lemma nonneg_N (C : SeminormedChainComplex) (i : ℕ) (a : Homology C (i + 1)) :
    0 ≤ N C i a := lower fun x _ => C.norm_nonneg _ x.1

lemma smul_le_N (C : SeminormedChainComplex) (i : ℕ) (r : ℝ) (a : Homology C (i + 1)) :
    N C i (r • a) ≤ |r| * N C i a := by
  by_cases hr : r = 0
  · subst r
    simpa using (upper (C := C) (i := i) (a := 0) 0 rfl).trans_eq (C.norm_zero (i + 1))
  apply (div_le_iff₀' (abs_pos.mpr hr)).mp
  apply lower
  intro x hx
  apply (div_le_iff₀' (abs_pos.mpr hr)).mpr
  exact (upper (r • x) (by simpa only [q, Submodule.Quotient.mk_smul] using congrArg (r • ·) hx)).trans_eq
    (C.norm_smul i.succ r x.1)

lemma map_le_N (C D : SeminormedChainComplex) (f : NormOneChainMap C D) (i : ℕ)
    (a : Homology C (i + 1)) : N D i (inducedHomology f (i + 1) a) ≤ N C i a := by
  apply lower
  rintro x rfl
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := D.addCommGroup i; letI := D.module i
  letI := D.addCommGroup (i + 1); letI := D.module (i + 1)
  let y : Z D i := ⟨f.map (i + 1) x.1, by rw [LinearMap.mem_ker, f.comm, LinearMap.mem_ker.mp x.2, map_zero]⟩
  exact (upper y rfl).trans (f.norm_le _ _)

lemma dual_N (C : SeminormedChainComplex) (i : ℕ) (K : ℝ) (f : BoundedCocycle C i K)
    (hK : 0 ≤ K) (z : Z C i) : |f.val z.1| ≤ K * N C i (q C i z) := by
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  by_cases h : K = 0
  · simpa [h] using f.bound z.1
  have hk : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
  rw [mul_comm, ← div_le_iff₀ hk]
  apply lower
  intro x hx
  obtain ⟨b, hb⟩ := (eq_boundary C i x z).mp hx
  have he : f.val x.1 = f.val z.1 := by
    have hh := f.cocycle b
    rw [hb, map_sub] at hh
    exact sub_eq_zero.mp hh
  rw [← he, div_le_iff₀ hk, mul_comm]
  exact f.bound x.1

lemma nearRel (C : SeminormedChainComplex) (i : ℕ)
    (S : letI := C.addCommGroup (i + 1); letI := C.module (i + 1); Submodule ℝ (C.obj (i + 1)))
    (z : C.obj (i + 1)) {e : ℝ} (he : 0 < e) :
    letI := C.addCommGroup (i + 1)
    ∃ b c, c ∈ S ∧ C.norm (i + 1) (z + C.d (i + 1) b + c) < relSimplicialNorm C i S z + e := by
  letI := C.addCommGroup (i + 1); letI := C.addCommGroup (i + 2)
  have hs : {r : ℝ | ∃ (b : C.obj (i + 2)) (c : C.obj (i + 1)),
      c ∈ S ∧ r = C.norm (i + 1) (z + C.d (i + 1) b + c)}.Nonempty :=
    ⟨_, 0, 0, S.zero_mem, rfl⟩
  obtain ⟨_, ⟨b, c, hc, rfl⟩, h⟩ := exists_lt_of_csInf_lt hs
    (lt_add_of_pos_right (relSimplicialNorm C i S z) he)
  exact ⟨b, c, hc, h⟩

lemma sumEq (C D : SeminormedChainComplex) (i : ℕ) (x : Z C i) (y : Z D i) :
    N (directSumL1 C D) i (q (directSumL1 C D) i ⟨(x.1, y.1), Prod.ext x.2 y.2⟩) =
      N C i (q C i x) + N D i (q D i y) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro e he
    obtain ⟨u, hu, huN⟩ := near (q C i x) (half_pos he)
    obtain ⟨v, hv, hvN⟩ := near (q D i y) (half_pos he)
    obtain ⟨b, hb⟩ := (eq_boundary C i u x).mp hu
    obtain ⟨c, hc⟩ := (eq_boundary D i v y).mp hv
    have hq := (eq_boundary (directSumL1 C D) i ⟨(u.1, v.1), Prod.ext u.2 v.2⟩
      ⟨(x.1, y.1), Prod.ext x.2 y.2⟩).mpr ⟨(b, c), Prod.ext hb hc⟩
    have h := upper _ hq
    change _ ≤ C.norm (i + 1) u.1 + D.norm (i + 1) v.1 at h
    linarith
  · apply lower
    intro w hw
    obtain ⟨b, hb⟩ := (eq_boundary (directSumL1 C D) i _ _).mp hw
    let u : Z C i := ⟨w.1.1, congrArg Prod.fst w.2⟩
    let v : Z D i := ⟨w.1.2, congrArg Prod.snd w.2⟩
    exact add_le_add (upper u ((eq_boundary C i u x).mpr ⟨b.1, congrArg Prod.fst hb⟩))
      (upper v ((eq_boundary D i v y).mpr ⟨b.2, congrArg Prod.snd hb⟩))

abbrev exampleC (k : ℝ) (hk : 0 ≤ k) : SeminormedChainComplex where
  obj _ := ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  norm _ x := k * |x|
  norm_nonneg _ _ := mul_nonneg hk (abs_nonneg _)
  norm_zero _ := by exact (congrArg (k * ·) abs_zero).trans (mul_zero _)
  norm_add_le _ x y := by
    exact (mul_le_mul_of_nonneg_left (abs_add_le x y) hk).trans_eq (mul_add _ _ _)
  norm_smul _ r x := by change k * |r * x| = _; rw [abs_mul, mul_left_comm]

lemma examNorm (k : ℝ) (hk : 0 ≤ k) :
    N (exampleC k hk) 0 (q (exampleC k hk) 0 ⟨1, rfl⟩) = k := by
  apply le_antisymm
  · exact (upper (C := exampleC k hk) (i := 0) ⟨1, rfl⟩ rfl).trans_eq (by change k * |(1 : ℝ)| = k; simp)
  · apply lower
    intro x hx
    obtain ⟨b, hb⟩ := (eq_boundary (exampleC k hk) 0 x ⟨1, rfl⟩).mp hx
    change (0 : ℝ) = (x.1 : ℝ) - 1 at hb
    change k ≤ k * |(x.1 : ℝ)|
    rw [sub_eq_zero.mp hb.symm, abs_one, mul_one]

def doubleMap : NormOneChainMap (exampleC 0 le_rfl) (exampleC 0 le_rfl) where
  map _ := (2 : ℝ) • LinearMap.id
  comm _ _ := by change (0 : ℝ) = 2 * 0; simp
  norm_le _ x := by change (0 : ℝ) * |2 * (x : ℝ)| ≤ 0 * |(x : ℝ)|; simp

end OMA.P_mo_187943

open OMA.P_mo_187943

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_187943.main := by
  have hom (C : SeminormedChainComplex) (i : ℕ) (r : ℝ) (a : Homology C (i + 1)) :
      N C i (r • a) = |r| * N C i a := by
    refine le_antisymm (smul_le_N C i r a) ?_
    by_cases hr : r = 0
    · simpa [hr] using nonneg_N C i (r • a)
    have h := smul_le_N C i r⁻¹ (r • a)
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul, abs_inv] at h
    apply (le_div_iff₀' (abs_pos.mpr hr)).mp
    simpa [div_eq_inv_mul] using h
  refine ⟨?_, map_le_N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C i
    refine ⟨nonneg_N C i, ?_, hom C i⟩
    · intro a b
      apply le_of_forall_pos_le_add
      intro e he
      obtain ⟨x, hx, hxN⟩ := near a (half_pos he)
      obtain ⟨y, hy, hyN⟩ := near b (half_pos he)
      have hq : q C i (x + y) = a + b := by
        change q C i x + q C i y = a + b
        rw [hx, hy]
      have h := (upper (x + y) hq).trans
        (C.norm_add_le (i + 1) x.1 y.1)
      linarith
  · intro C f i d a hd ha
    have h := map_le_N C C f i a
    rw [ha, hom] at h
    exact le_antisymm (by nlinarith [nonneg_N C i a]) (nonneg_N C i a)
  · intro C n K f hK z
    exact dual_N C n K f hK z
  · intro C₁ C₂ C n j₁ j₂ S₁ S₂ z₁ z₂ z hm hg hd
    letI := C₁.addCommGroup (n + 1); letI := C₂.addCommGroup (n + 1)
    letI := C.addCommGroup (n + 1)
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro e he
      have he' : 0 < e / 3 := by positivity
      obtain ⟨b₁, c₁, hc₁, h₁⟩ := nearRel C₁ n S₁ z₁ he'
      obtain ⟨b₂, c₂, hc₂, h₂⟩ := nearRel C₂ n S₂ z₂ he'
      obtain ⟨w, hw, hwN, hq⟩ := hm _ he' b₁ c₁ hc₁ b₂ c₂ hc₂
      have h := upper ⟨_, hw⟩ hq
      have h₃ := C.norm_add_le (n + 1)
        (j₁.map _ (z₁ + C₁.d _ b₁ + c₁) + j₂.map _ (z₂ + C₂.d _ b₂ + c₂)) w
      have h₄ := C.norm_add_le (n + 1) (j₁.map _ (z₁ + C₁.d _ b₁ + c₁))
        (j₂.map _ (z₂ + C₂.d _ b₂ + c₂))
      linarith [j₁.norm_le (n + 1) (z₁ + C₁.d _ b₁ + c₁), j₂.norm_le (n + 1) (z₂ + C₂.d _ b₂ + c₂)]
    · apply le_of_forall_pos_le_add
      intro e he
      obtain ⟨⟨f₁, h₁, hf₁⟩, ⟨f₂, h₂, hf₂⟩⟩ := hd (e / 2) (half_pos he)
      obtain ⟨f, hf⟩ := hg f₁ f₂ h₁ h₂
      have h := (le_abs_self (f.val z.1)).trans (dual_N C n 1 f zero_le_one z)
      rw [hf, one_mul] at h
      linarith
  · intro C D n x y
    exact sumEq C D n x y
  · exact ⟨exampleC 1 zero_le_one, ⟨1, rfl⟩, examNorm 1 zero_le_one⟩
  · refine ⟨exampleC 0 le_rfl, doubleMap, ⟨1, rfl⟩, ?_, rfl, examNorm 0 le_rfl⟩
    intro h
    obtain ⟨b, hb⟩ := (eq_boundary (exampleC 0 le_rfl) 0 ⟨1, rfl⟩ 0).mp h
    change (0 : ℝ) = 1 - 0 at hb
    norm_num at hb
