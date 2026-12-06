import OMAStatements.S_mo_356416

namespace OMA.Disp

open scoped DirectSum
open DirectSum

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → A)

abbrev N (i : ι) : Submodule A A := Ideal.span ({v i} : Set A)
abbrev M := ⨁ i, ↥(N v i)

abbrev T : TwoSidedIdeal (Module.End A (M v)) :=
  TwoSidedIdeal.span {f : Module.End A (M v) |
    ∃ (d : ℕ) (s : M v →ₗ[A] (Fin d → A)) (t : (Fin d → A) →ₗ[A] M v), t.comp s = f}

def gen (i : ι) : M v := lof A ι (fun i => ↥(N v i)) i ⟨v i, Ideal.mem_span_singleton_self _⟩

def Phi (i j : ι) : Module.End A (M v) →+ A where
  toFun f := (component A ι (fun i => ↥(N v i)) j (f (gen v i)) : A)
  map_zero' := by simp
  map_add' f g := by simp

lemma Phi_apply (i j : ι) (f : Module.End A (M v)) :
    Phi v i j f = (component A ι (fun i => ↥(N v i)) j (f (gen v i)) : A) := rfl

lemma Phi_smul (i j : ι) (a : A) (f : Module.End A (M v)) : Phi v i j (a • f) = a * Phi v i j f := by
  simp [Phi_apply]

/-- decomposition of an element -/
lemma decomp (m : M v) : ∃ c : ι → A, (∀ k, ((component A ι _ k m : N v k) : A) = c k * v k) ∧
    m = ∑ k, c k • gen v k := by
  have : ∀ k, ∃ c, ((component A ι _ k m : N v k) : A) = c * v k := by
    intro k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (component A ι _ k m).2
    exact ⟨c, hc.symm⟩
  choose c hc using this
  refine ⟨c, hc, ?_⟩
  conv_lhs => rw [← DirectSum.sum_univ_of m]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gen, ← LinearMap.map_smul, ← DirectSum.lof_eq_of A]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_smul]; exact hc k

lemma smul_gen_eq_zero {i : ι} {s : A} (hs : s * v i = 0) : s • gen v i = 0 := by
  rw [gen, ← LinearMap.map_smul]
  have : (s • (⟨v i, Ideal.mem_span_singleton_self _⟩ : N v i)) = 0 := Subtype.ext (by simpa using hs)
  rw [this, map_zero]

lemma comp_mem (j : ι) (m : M v) : ∃ a, ((component A ι _ j m : N v j) : A) = a * v j := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (component A ι _ j m).2
  exact ⟨c, hc.symm⟩

variable {v} in
lemma Phi_DA (hDA : ∀ i a, (∀ s, s * v i = 0 → s * a = 0) → ∃ u, a = v i * u)
    (g : Module.End A (M v)) (k j : ι) : ∃ u, Phi v k j g = v k * u := by
  apply hDA
  intro s hs
  rw [Phi_apply, ← smul_eq_mul, ← Submodule.coe_smul, ← LinearMap.map_smul, ← LinearMap.map_smul,
    smul_gen_eq_zero v hs, map_zero, map_zero]
  rfl

lemma Phi_mul_eq (i j : ι) (g x : Module.End A (M v)) (c : ι → A)
    (hsum : x (gen v i) = ∑ k, c k • gen v k) :
    Phi v i j (g * x) = ∑ k, c k * Phi v k j g := by
  rw [Phi_apply, Module.End.mul_apply, hsum, map_sum, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, Submodule.coe_smul, smul_eq_mul, Phi_apply]

variable {v} in
lemma invariant (hDA : ∀ i a, (∀ s, s * v i = 0 → s * a = 0) → ∃ u, a = v i * u)
    (f : Module.End A (M v)) (hf : f ∈ T v) : ∀ i j, ∃ e, Phi v i j f = v i * v j * e := by
  induction hf using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨d, s, t, rfl⟩ := hx
    intro i j
    have hcoord : ∀ l, ∃ u, s (gen v i) l = v i * u := by
      intro l
      apply hDA
      intro s' hs'
      have : s' • s (gen v i) = 0 := by rw [← LinearMap.map_smul, smul_gen_eq_zero v hs', map_zero]
      simpa using congrFun this l
    choose u hu using hcoord
    have hsu : s (gen v i) = v i • u := by funext l; simp [hu]
    obtain ⟨a, ha⟩ := comp_mem v j (t u)
    refine ⟨a, ?_⟩
    rw [Phi_apply, LinearMap.comp_apply, hsu, LinearMap.map_smul, LinearMap.map_smul,
      Submodule.coe_smul, ha, smul_eq_mul]
    ring
  | zero => intro i j; exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i j
    obtain ⟨e1, h1⟩ := hx i j
    obtain ⟨e2, h2⟩ := hy i j
    exact ⟨e1 + e2, by rw [map_add, h1, h2]; ring⟩
  | neg x _ hx =>
    intro i j
    obtain ⟨e1, h1⟩ := hx i j
    exact ⟨-e1, by rw [map_neg, h1]; ring⟩
  | left_absorb g x _ hx =>
    intro i j
    obtain ⟨c, hc, hsum⟩ := decomp v (x (gen v i))
    rw [Phi_mul_eq v i j g x c hsum]
    have : ∀ k, ∃ e, c k * Phi v k j g = v i * v j * e := by
      intro k
      obtain ⟨e, he⟩ := hx i k
      obtain ⟨u, hu⟩ := Phi_DA hDA g k j
      obtain ⟨a, ha⟩ := comp_mem v j (g (gen v k))
      rw [← Phi_apply] at ha
      have hck : c k * v k = v i * v k * e := by rw [← hc k, ← he]; rfl
      refine ⟨e * a, ?_⟩
      calc c k * Phi v k j g = (c k * v k) * u := by rw [hu]; ring
        _ = v i * e * (v k * u) := by rw [hck]; ring
        _ = v i * v j * (e * a) := by rw [← hu, ha]; ring
    choose e he using this
    exact ⟨∑ k, e k, by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => he k⟩
  | right_absorb g x _ hx =>
    intro i j
    obtain ⟨c, hc, hsum⟩ := decomp v (g (gen v i))
    rw [Phi_mul_eq v i j x g c hsum]
    have : ∀ k, ∃ e, c k * Phi v k j x = v i * v j * e := by
      intro k
      obtain ⟨e, he⟩ := hx k j
      obtain ⟨u, hu⟩ := Phi_DA hDA g i k
      have hck : c k * v k = v i * u := by rw [← hc k, ← hu]; rfl
      refine ⟨u * e, ?_⟩
      rw [he]
      calc c k * (v k * v j * e) = (c k * v k) * v j * e := by ring
        _ = v i * v j * (u * e) := by rw [hck]; ring
    choose e he using this
    exact ⟨∑ k, e k, by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => he k⟩

def Eb (i j : ι) (g : N v i →ₗ[A] N v j) : Module.End A (M v) :=
  lof A ι (fun i => ↥(N v i)) j ∘ₗ g ∘ₗ component A ι (fun i => ↥(N v i)) i

lemma Eb_mem (i j : ι) (g : N v i →ₗ[A] N v j) (e : A)
    (h : (g ⟨v i, Ideal.mem_span_singleton_self _⟩ : A) = e * v j * v i) : Eb v i j g ∈ T v := by
  apply TwoSidedIdeal.subset_span
  have hmem : e * v j ∈ N v j := Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  refine ⟨1, LinearMap.pi (fun _ => (N v i).subtype ∘ₗ component A ι (fun i => ↥(N v i)) i),
    lof A ι (fun i => ↥(N v i)) j ∘ₗ LinearMap.toSpanSingleton A (N v j) ⟨e * v j, hmem⟩ ∘ₗ
      LinearMap.proj 0, ?_⟩
  apply LinearMap.ext
  intro m
  simp only [Eb, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply]
  congr 1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (component A ι (fun i => ↥(N v i)) i m).2
  have hy : component A ι (fun i => ↥(N v i)) i m = a • ⟨v i, Ideal.mem_span_singleton_self _⟩ :=
    Subtype.ext (by simp [ha])
  rw [hy, LinearMap.map_smul]
  apply Subtype.ext
  simp only [Submodule.coe_subtype, Submodule.coe_smul, smul_eq_mul, LinearMap.toSpanSingleton_apply]
  rw [map_smul g, Submodule.coe_smul, h, smul_eq_mul]; ring

lemma decompEnd (f : Module.End A (M v)) :
    f = ∑ i, ∑ j, Eb v i j (component A ι (fun i => ↥(N v i)) j ∘ₗ f ∘ₗ lof A ι (fun i => ↥(N v i)) i) := by
  apply LinearMap.ext
  intro m
  simp only [LinearMap.sum_apply, Eb, LinearMap.comp_apply]
  have h1 : ∀ i, ∑ j, lof A ι (fun i => ↥(N v i)) j (component A ι (fun i => ↥(N v i)) j
      (f (lof A ι (fun i => ↥(N v i)) i (component A ι (fun i => ↥(N v i)) i m)))) =
      f (lof A ι (fun i => ↥(N v i)) i (component A ι (fun i => ↥(N v i)) i m)) := by
    intro i
    conv_rhs => rw [← DirectSum.sum_univ_of (f _)]
    rfl
  simp only [h1]
  rw [← map_sum]
  congr 1
  conv_lhs => rw [← DirectSum.sum_univ_of m]
  rfl

omit [Fintype ι] in
lemma comp_lof_ne {i k : ι} (h : k ≠ i) (y : N v k) :
    component A ι (fun i => ↥(N v i)) i (lof A ι (fun i => ↥(N v i)) k y) = 0 := by
  rw [DirectSum.component.of, dif_neg h]

omit [Fintype ι] in
lemma Phi_Eb_self (i j : ι) (g : N v i →ₗ[A] N v j) :
    Phi v i j (Eb v i j g) = (g ⟨v i, Ideal.mem_span_singleton_self _⟩ : A) := by
  simp [Phi_apply, Eb, gen]

lemma Phi_Eb_ne (i j k l : ι) (g : N v i →ₗ[A] N v j) (h : ¬ (k = i ∧ l = j)) :
    Phi v k l (Eb v i j g) = 0 := by
  rw [Phi_apply, Eb, LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hk : k = i
  · have hl : j ≠ l := fun h' => h ⟨hk, h'.symm⟩
    rw [comp_lof_ne v hl]; rfl
  · rw [gen, comp_lof_ne v hk, map_zero, map_zero]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma ann_kill (i j : ι) (g : N v i →ₗ[A] N v j) (s : A) (hs : s * v i = 0) :
    s * (g ⟨v i, Ideal.mem_span_singleton_self _⟩ : A) = 0 := by
  have : (s • (⟨v i, Ideal.mem_span_singleton_self _⟩ : N v i)) = 0 := Subtype.ext (by simpa using hs)
  rw [← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, this, map_zero]; rfl

def gb (i j : ι) (c : A) (hc : ∀ y ∈ N v i, c * y ∈ N v j) : N v i →ₗ[A] N v j where
  toFun y := ⟨c * y, hc y y.2⟩
  map_add' y z := Subtype.ext (by simp [mul_add])
  map_smul' a y := Subtype.ext (by simp; ring)

omit [Fintype ι] [DecidableEq ι] in
lemma gb_apply (i j : ι) (c : A) (hc : ∀ y ∈ N v i, c * y ∈ N v j) (y : N v i) :
    (gb v i j c hc y : A) = c * y := rfl

lemma Eb_sub_sum (i j : ι) {L : Type*} (s : Finset L) (g : N v i →ₗ[A] N v j) (a : L → A)
    (h : L → (N v i →ₗ[A] N v j)) :
    Eb v i j (g - ∑ l ∈ s, a l • h l) = Eb v i j g - ∑ l ∈ s, a l • Eb v i j (h l) := by
  apply LinearMap.ext; intro m
  simp [Eb, LinearMap.sum_apply]

variable (K : Type*) [Field K] [Algebra K A]

variable {v} in
theorem upper (hDA : ∀ i a, (∀ s, s * v i = 0 → s * a = 0) → ∃ u, a = v i * u)
    (n : ι → ι → ℕ) (c₀ : ∀ i j, Fin (n i j) → A)
    (hc₀ : ∀ i j l, ∀ y ∈ N v i, c₀ i j l * y ∈ N v j)
    (hcov : ∀ i j (u b : A), v i * u = b * v j → ∃ (k : Fin (n i j) → K) (e : A),
       v i * u = ∑ l, algebraMap K A (k l) * c₀ i j l * v i + e * v j * v i) :
    ∃ F : (∀ p : ι × ι, Fin (n p.1 p.2) → K) → (T v).ringCon.Quotient, Function.Surjective F := by
  refine ⟨fun k => (T v).ringCon.mk' (∑ p : ι × ι, ∑ l, algebraMap K A (k p l) •
      Eb v p.1 p.2 (gb v p.1 p.2 (c₀ p.1 p.2 l) (hc₀ p.1 p.2 l))), ?_⟩
  intro q
  obtain ⟨f, rfl⟩ := RingCon.mk'_surjective (c := (T v).ringCon) q
  have key : ∀ p : ι × ι, ∃ (k : Fin (n p.1 p.2) → K) (e : A),
      ((component A ι (fun i => ↥(N v i)) p.2 ∘ₗ f ∘ₗ lof A ι (fun i => ↥(N v i)) p.1)
        ⟨v p.1, Ideal.mem_span_singleton_self _⟩ : A) =
      ∑ l, algebraMap K A (k l) * c₀ p.1 p.2 l * v p.1 + e * v p.2 * v p.1 := by
    intro p
    set g := (component A ι (fun i => ↥(N v i)) p.2 ∘ₗ f ∘ₗ lof A ι (fun i => ↥(N v i)) p.1)
    obtain ⟨u, hu⟩ := hDA p.1 _ (fun s hs => ann_kill v p.1 p.2 g s hs)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (g ⟨v p.1, Ideal.mem_span_singleton_self _⟩).2
    rw [hu]
    exact hcov p.1 p.2 u b (by rw [← hu, hb])
  choose k e hke using key
  refine ⟨k, ?_⟩
  show ((_ : Module.End A (M v)) : (T v).ringCon.Quotient) = ((f : Module.End A (M v)) : _)
  rw [RingCon.eq]
  refine RingCon.symm _ ?_
  rw [TwoSidedIdeal.rel_iff]
  nth_rewrite 1 [decompEnd v f]
  rw [← Fintype.sum_prod_type']
  have hs : ∀ p : ι × ι, Eb v p.1 p.2 (component A ι (fun i ↦ ↥(N v i)) p.2 ∘ₗ f ∘ₗ
      lof A ι (fun i ↦ ↥(N v i)) p.1) - ∑ l, (algebraMap K A) (k p l) •
      Eb v p.1 p.2 (gb v p.1 p.2 (c₀ p.1 p.2 l) (hc₀ p.1 p.2 l)) ∈ T v := ?_
  · have := sum_mem (t := (Finset.univ : Finset (ι × ι))) (fun p _ => hs p)
    convert this using 1
    exact (Finset.sum_sub_distrib (G := Module.End A (M v)) _ _).symm
  intro p
  rw [← Eb_sub_sum]
  apply Eb_mem v p.1 p.2 _ (e p)
  rw [LinearMap.sub_apply, Submodule.coe_sub, hke p, LinearMap.sum_apply,
    Submodule.coe_sum]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, gb_apply, smul_eq_mul, mul_assoc]
  abel

lemma Phi_S (n : ι → ι → ℕ) (c₀ : ∀ i j, Fin (n i j) → A)
    (hc₀ : ∀ i j l, ∀ y ∈ N v i, c₀ i j l * y ∈ N v j) (a : ∀ p : ι × ι, Fin (n p.1 p.2) → A) (i j : ι) :
    Phi v i j (∑ p : ι × ι, ∑ l, a p l • Eb v p.1 p.2 (gb v p.1 p.2 (c₀ p.1 p.2 l) (hc₀ p.1 p.2 l))) =
      ∑ l, a (i, j) l * (c₀ i j l * v i) := by
  rw [map_sum, Finset.sum_eq_single (i, j)]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Phi_smul, Phi_Eb_self, gb_apply]
  · intro p _ hp
    rw [map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Phi_smul, Phi_Eb_ne, mul_zero]
    rintro ⟨h1, h2⟩
    exact hp (Prod.ext h1.symm h2.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

variable {v} in
theorem lower (hDA : ∀ i a, (∀ s, s * v i = 0 → s * a = 0) → ∃ u, a = v i * u)
    (n : ι → ι → ℕ) (c₀ : ∀ i j, Fin (n i j) → A)
    (hc₀ : ∀ i j l, ∀ y ∈ N v i, c₀ i j l * y ∈ N v j)
    (hinj : ∀ i j (k : Fin (n i j) → K) (e : A),
       ∑ l, algebraMap K A (k l) * c₀ i j l * v i = v i * v j * e → k = 0) :
    ∃ G : (∀ p : ι × ι, Fin (n p.1 p.2) → K) → (T v).ringCon.Quotient, Function.Injective G := by
  refine ⟨fun k => (T v).ringCon.mk' (∑ p : ι × ι, ∑ l, algebraMap K A (k p l) •
      Eb v p.1 p.2 (gb v p.1 p.2 (c₀ p.1 p.2 l) (hc₀ p.1 p.2 l))), ?_⟩
  intro k k' hkk
  change ((_ : Module.End A (M v)) : (T v).ringCon.Quotient) = ((_ : Module.End A (M v)) : _) at hkk
  rw [RingCon.eq, TwoSidedIdeal.rel_iff] at hkk
  funext p
  obtain ⟨i, j⟩ := p
  obtain ⟨e, he⟩ := invariant hDA _ hkk i j
  have h2 := Phi_S v n c₀ hc₀ (fun p l => algebraMap K A (k p l)) i j
  have h3 := Phi_S v n c₀ hc₀ (fun p l => algebraMap K A (k' p l)) i j
  rw [map_sub, h2, h3] at he
  have := hinj i j (fun l => k (i, j) l - k' (i, j) l) e (by
    rw [← he, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_sub]; ring)
  funext l
  have := congrFun this l
  simpa [sub_eq_zero] using this

omit [Fintype ι] [DecidableEq ι] [Algebra K A] in
theorem final [Fintype K] (d : ℕ) (hd : d = 4) (b₁ b₂ : Fin d → A) (v w : Fin 4 → A)
    (h1 : ∀ i, b₁ i = v (finCongr hd i)) (h2 : ∀ i, b₂ i = w (finCongr hd i))
    (hDAv : ∀ i a, (∀ s, s * v i = 0 → s * a = 0) → ∃ u, a = v i * u)
    (hDAw : ∀ i a, (∀ s, s * w i = 0 → s * a = 0) → ∃ u, a = w i * u)
    [Algebra K A]
    (n1 : Fin 4 → Fin 4 → ℕ) (c1 : ∀ i j, Fin (n1 i j) → A)
    (hc1 : ∀ i j l, ∀ y ∈ N v i, c1 i j l * y ∈ N v j)
    (hinj : ∀ i j (k : Fin (n1 i j) → K) (e : A),
       ∑ l, algebraMap K A (k l) * c1 i j l * v i = v i * v j * e → k = 0)
    (n2 : Fin 4 → Fin 4 → ℕ) (c2 : ∀ i j, Fin (n2 i j) → A)
    (hc2 : ∀ i j l, ∀ y ∈ N w i, c2 i j l * y ∈ N w j)
    (hcov : ∀ i j (u b : A), w i * u = b * w j → ∃ (k : Fin (n2 i j) → K) (e : A),
       w i * u = ∑ l, algebraMap K A (k l) * c2 i j l * w i + e * w j * w i)
    (hlt : Fintype.card (∀ p : Fin 4 × Fin 4, Fin (n2 p.1 p.2) → K) <
      Fintype.card (∀ p : Fin 4 × Fin 4, Fin (n1 p.1 p.2) → K))
    (e : (T b₁).ringCon.Quotient ≃+* (T b₂).ringCon.Quotient) : False := by
  subst hd
  have hb1 : b₁ = v := funext fun i => by simpa using h1 i
  have hb2 : b₂ = w := funext fun i => by simpa using h2 i
  subst hb1 hb2
  obtain ⟨G, hG⟩ := lower K hDAv n1 c1 hc1 hinj
  obtain ⟨F, hF⟩ := upper K hDAw n2 c2 hc2 hcov
  have hinj' : Function.Injective (Function.surjInv hF ∘ e ∘ G) :=
    (Function.injective_surjInv hF).comp (e.injective.comp hG)
  have := Fintype.card_le_of_injective _ hinj'
  omega

end OMA.Disp

namespace OMA.Ex

universe u

def K : Type u := ULift.{u} (ZMod 3)

instance : Field K := inferInstanceAs (Field (ULift.{u} (ZMod 3)))
instance : Fintype K := inferInstanceAs (Fintype (ULift.{u} (ZMod 3)))
instance : DecidableEq K := inferInstanceAs (DecidableEq (ULift.{u} (ZMod 3)))

lemma K3 : (3 : K.{u}) = 0 := by
  change ((3 : ULift.{u} (ZMod 3)) = 0)
  exact ULift.ext _ _ (by simp; decide)

lemma cardK : Fintype.card K.{u} = 3 := by
  change Fintype.card (ULift.{u} (ZMod 3)) = 3
  simp
abbrev P := MvPolynomial (Fin 2) K
noncomputable abbrev I : Ideal P := Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}
abbrev A := P ⧸ I

noncomputable abbrev x : A := Ideal.Quotient.mk I (MvPolynomial.X 0)
noncomputable abbrev y : A := Ideal.Quotient.mk I (MvPolynomial.X 1)

lemma hx2 : x ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

lemma hy2 : y ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

noncomputable def E (a b c d : K) : A :=
  algebraMap K A a + algebraMap K A b * x + algebraMap K A c * y + algebraMap K A d * (x * y)

lemma E_mul (a b c d a' b' c' d' : K) : E a b c d * E a' b' c' d' =
    E (a * a') (a * b' + b * a') (a * c' + c * a') (a * d' + b * c' + c * b' + d * a') := by
  simp only [E, map_add, map_mul]
  linear_combination (algebraMap K A b * algebraMap K A b' + (algebraMap K A b * algebraMap K A d' + algebraMap K A d * algebraMap K A b') * y + algebraMap K A d * algebraMap K A d' * y ^ 2) * hx2 + (algebraMap K A c * algebraMap K A c' + (algebraMap K A c * algebraMap K A d' + algebraMap K A d * algebraMap K A c') * x) * hy2

lemma E_add (a b c d a' b' c' d' : K) : E a b c d + E a' b' c' d' =
    E (a + a') (b + b') (c + c') (d + d') := by
  simp only [E, map_add]; ring

lemma E_one : (1 : A) = E 1 0 0 0 := by simp [E]
lemma E_zero : (0 : A) = E 0 0 0 0 := by simp [E]
lemma E_x : x = E 0 1 0 0 := by simp [E]
lemma E_y : y = E 0 0 1 0 := by simp [E]
lemma E_xy : x * y = E 0 0 0 1 := by simp [E]
lemma E_alg (k : K) : algebraMap K A k = E k 0 0 0 := by simp [E]

lemma E_surj (z : A) : ∃ a b c d, z = E a b c d := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, 0, 0, by rw [← E_alg]; rfl⟩
  | add p q hp hq =>
    obtain ⟨a, b, c, d, h1⟩ := hp
    obtain ⟨a', b', c', d', h2⟩ := hq
    exact ⟨_, _, _, _, by rw [map_add, h1, h2, E_add]⟩
  | mul_X p i hp =>
    obtain ⟨a, b, c, d, h1⟩ := hp
    rw [map_mul, h1]
    fin_cases i
    · exact ⟨_, _, _, _, by change E a b c d * x = _; rw [E_x, E_mul]⟩
    · exact ⟨_, _, _, _, by change E a b c d * y = _; rw [E_y, E_mul]⟩

abbrev B := DualNumber (DualNumber K)


noncomputable def fB : Fin 2 → B := ![DualNumber.eps, TrivSqZeroExt.inl DualNumber.eps]

lemma phi_ker : ∀ p ∈ I, (MvPolynomial.aeval fB) p = 0 := by
  intro p hp
  have hle : I ≤ RingHom.ker (MvPolynomial.aeval fB : P →ₐ[K] B) := by
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · simp [fB]
    · show (MvPolynomial.aeval fB) (MvPolynomial.X 1 ^ 2) = 0
      rw [map_pow, MvPolynomial.aeval_X]
      show (TrivSqZeroExt.inl DualNumber.eps : B) ^ 2 = 0
      rw [pow_two, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]
  exact hle hp

noncomputable def phi : A →ₐ[K] B := Ideal.Quotient.liftₐ I (MvPolynomial.aeval fB) phi_ker

lemma algB (a : K) : algebraMap K B a = TrivSqZeroExt.inl (TrivSqZeroExt.inl a) := rfl

lemma phi_x : phi x = DualNumber.eps := by
  change MvPolynomial.aeval fB (MvPolynomial.X 0) = _; simp [fB]

lemma phi_y : phi y = TrivSqZeroExt.inl DualNumber.eps := by
  change MvPolynomial.aeval fB (MvPolynomial.X 1) = _; simp [fB]

lemma phi_E (a b c d : K) : phi (E a b c d) =
    TrivSqZeroExt.inl (TrivSqZeroExt.inl a + TrivSqZeroExt.inr c) +
      TrivSqZeroExt.inr (TrivSqZeroExt.inl b + TrivSqZeroExt.inr d) := by
  simp only [E, map_add, map_mul, AlgHom.commutes, phi_x, phi_y]
  ext <;> simp [algB]

lemma E_inj {a b c d a' b' c' d' : K} (h : E a b c d = E a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h' := congrArg phi h
  rw [phi_E, phi_E] at h'
  have h1 := congrArg (fun z : B => z.fst.fst) h'
  have h2 := congrArg (fun z : B => z.snd.fst) h'
  have h3 := congrArg (fun z : B => z.fst.snd) h'
  have h4 := congrArg (fun z : B => z.snd.snd) h'
  simp at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

lemma E_eq_iff {a b c d a' b' c' d' : K} :
    E a b c d = E a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · exact E_inj
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma E_smul (k a b c d : K) : k • E a b c d = E (k * a) (k * b) (k * c) (k * d) := by
  simp only [E, smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, smul_mul_assoc]

noncomputable def psi1 : (Fin 4 → K) →ₗ[K] A where
  toFun c := E (c 0) (c 1) (c 2) (c 3)
  map_add' c d := by simp only [Pi.add_apply, E_add]
  map_smul' k c := by simp only [Pi.smul_apply, smul_eq_mul, E_smul, RingHom.id_apply]

noncomputable def psi2 : (Fin 4 → K) →ₗ[K] A where
  toFun c := E (c 0) (c 1 + c 2) (c 2) (c 3)
  map_add' c d := by simp only [Pi.add_apply, E_add]; congr 1; ring
  map_smul' k c := by simp only [Pi.smul_apply, smul_eq_mul, E_smul, RingHom.id_apply]; congr 1; ring

lemma psi1_bij : Function.Bijective psi1 := by
  constructor
  · intro c d h
    obtain ⟨h0, h1, h2, h3⟩ := E_inj h
    funext i; fin_cases i <;> assumption
  · intro z
    obtain ⟨a, b, c, d, rfl⟩ := E_surj z
    exact ⟨![a, b, c, d], rfl⟩

lemma psi2_bij : Function.Bijective psi2 := by
  constructor
  · intro c d h
    obtain ⟨h0, h1, h2, h3⟩ := E_inj h
    funext i; fin_cases i
    · exact h0
    · simpa [h2] using h1
    · exact h2
    · exact h3
  · intro z
    obtain ⟨a, b, c, d, rfl⟩ := E_surj z
    exact ⟨![a, b - c, c, d], by simp [psi2]⟩

noncomputable def bas1 : Module.Basis (Fin 4) K A :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective psi1 psi1_bij).symm
noncomputable def bas2 : Module.Basis (Fin 4) K A :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective psi2 psi2_bij).symm

noncomputable def v1 : Fin 4 → A := ![E 1 0 0 0, E 0 1 0 0, E 0 0 1 0, E 0 0 0 1]
noncomputable def v2 : Fin 4 → A := ![E 1 0 0 0, E 0 1 0 0, E 0 1 1 0, E 0 0 0 1]

lemma bas1_eq (i : Fin 4) : bas1 i = v1 i := by
  rw [bas1, Module.Basis.coe_ofEquivFun]
  fin_cases i <;> simp [psi1, v1, Pi.single_apply]

lemma bas2_eq (i : Fin 4) : bas2 i = v2 i := by
  rw [bas2, Module.Basis.coe_ofEquivFun]
  fin_cases i <;> simp [psi2, v2, Pi.single_apply]

lemma finrankA : Module.finrank K A = 4 := by
  rw [Module.finrank_eq_card_basis bas1]; simp

instance : Module.Finite K A := Module.Finite.of_basis bas1

lemma isUnit_E (a b c d : K) (h : a ≠ 0) : IsUnit (E a b c d) := by
  refine IsUnit.of_mul_eq_one (E a⁻¹ (-b * a⁻¹ ^ 2) (-c * a⁻¹ ^ 2) (2 * b * c * a⁻¹ ^ 3 - d * a⁻¹ ^ 2)) ?_
  rw [E_mul, E_one, E_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

instance : Nontrivial A := ⟨⟨E 1 0 0 0, E 0 0 0 0, fun h => by
  have := (E_inj h).1; exact absurd this (by decide)⟩⟩

instance : IsLocalRing A := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z => ?_
  obtain ⟨a, b, c, d, rfl⟩ := E_surj z
  by_cases ha : a = 0
  · right
    rw [E_one, show E 1 0 0 0 - E a b c d = E (1 - a) (-b) (-c) (-d) by
      rw [sub_eq_iff_eq_add, E_add]; simp]
    exact isUnit_E _ _ _ _ (by simp [ha])
  · left; exact isUnit_E _ _ _ _ ha

noncomputable def ell : A →ₗ[K] K :=
  LinearMap.proj 3 ∘ₗ (LinearEquiv.ofBijective psi1 psi1_bij).symm.toLinearMap

lemma ell_E (a b c d : K) : ell (E a b c d) = d := by
  have : (LinearEquiv.ofBijective psi1 psi1_bij).symm (E a b c d) = ![a, b, c, d] := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp [ell, this]

lemma sepE (z : A) (h : ∀ w, ell (z * w) = 0) : z = 0 := by
  obtain ⟨a, b, c, d, rfl⟩ := E_surj z
  have h1 := h (E 0 0 0 1); have h2 := h (E 0 0 1 0)
  have h3 := h (E 0 1 0 0); have h4 := h (E 1 0 0 0)
  simp only [E_mul, ell_E, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
  rw [E_zero, E_eq_iff]
  exact ⟨h1, h2, h3, h4⟩

lemma frob : (LinearMap.compr₂ (LinearMap.mul K A) ell).Nondegenerate := by
  constructor
  · intro z hz
    exact sepE z fun w => by simpa using hz w
  · intro z hz
    exact sepE z fun w => by simpa [mul_comm] using hz w

lemma I_le : I ≤ (Ideal.span (Set.range MvPolynomial.X) : Ideal P) ^ 2 := by
  refine Ideal.span_le.mpr ?_
  rintro _ (rfl | rfl)
  · exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) 2
  · exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 1)) 2

lemma X3_mem (i j k : Fin 2) :
    (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k : P) ∈ I := by
  have h0 : (MvPolynomial.X 0 ^ 2 : P) ∈ I := Ideal.subset_span (by simp)
  have h1 : (MvPolynomial.X 1 ^ 2 : P) ∈ I := Ideal.subset_span (by simp)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
  first
  | (convert Ideal.mul_mem_right (MvPolynomial.X 0) _ h0 using 1; ring1)
  | (convert Ideal.mul_mem_right (MvPolynomial.X 1) _ h0 using 1; ring1)
  | (convert Ideal.mul_mem_right (MvPolynomial.X 0) _ h1 using 1; ring1)
  | (convert Ideal.mul_mem_right (MvPolynomial.X 1) _ h1 using 1; ring1)

lemma J3_le : (Ideal.span (Set.range MvPolynomial.X) : Ideal P) ^ 3 ≤ I := by
  rw [pow_succ, pow_succ, pow_one, Ideal.span_mul_span', Ideal.span_mul_span', Ideal.span_le]
  intro z hz
  obtain ⟨_, ⟨p, ⟨i, rfl⟩, q, ⟨j, rfl⟩, rfl⟩, r, ⟨k, rfl⟩, rfl⟩ := Set.mem_mul.mp hz
  exact X3_mem i j k

def nn1 (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 1, 1 => 2 | 2, 2 => 2 | 1, 3 => 1 | 3, 1 => 1 | 2, 3 => 1 | 3, 2 => 1 | 3, 3 => 1 | _, _ => 0

def nn2 (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 1, 1 => 2 | 2, 2 => 1 | 1, 3 => 1 | 3, 1 => 1 | 2, 3 => 1 | 3, 2 => 1 | 3, 3 => 1 | _, _ => 0

noncomputable def tab (i j : Fin 4) (l : ℕ) : A :=
  match i.val, j.val, l with
  | 1, 1, 1 => E 0 0 1 0
  | 2, 2, 1 => E 0 1 0 0
  | 1, 3, _ => E 0 0 1 0
  | 2, 3, _ => E 0 1 0 0
  | _, _, _ => E 1 0 0 0

def Pinj (v : Fin 4 → A) (i j : Fin 4) (m : ℕ) : Prop :=
  ∀ (k : Fin m → K) (e : A),
    ∑ l : Fin m, algebraMap K A (k l) * tab i j l.val * v i = v i * v j * e → k = 0

lemma Pinj_zero (v : Fin 4 → A) (i j : Fin 4) : Pinj v i j 0 := fun k _ _ => funext fun l => l.elim0

lemma Pinj1_11 : Pinj v1 1 1 2 := by
  intro k e h
  obtain ⟨a, b, c, d, rfl⟩ := E_surj e
  simp [Fin.sum_univ_two, tab, v1, E_alg, E_mul, E_add, E_eq_iff] at h
  funext l; fin_cases l <;> simp_all

lemma Pinj1_22 : Pinj v1 2 2 2 := by
  intro k e h
  obtain ⟨a, b, c, d, rfl⟩ := E_surj e
  simp [Fin.sum_univ_two, tab, v1, E_alg, E_mul, E_add, E_eq_iff] at h
  funext l; fin_cases l <;> simp_all

lemma Pinj1_13 : Pinj v1 1 3 1 := by
  intro k e h
  obtain ⟨a, b, c, d, rfl⟩ := E_surj e
  simp [Fin.sum_univ_two, tab, v1, E_alg, E_mul, E_add, E_eq_iff] at h
  funext l; fin_cases l <;> simp_all

lemma Pinj1_31 : Pinj v1 3 1 1 := by
  intro k e h
  obtain ⟨a, b, c, d, rfl⟩ := E_surj e
  simp [Fin.sum_univ_two, tab, v1, E_alg, E_mul, E_add, E_eq_iff] at h
  funext l; fin_cases l <;> simp_all

lemma Pinj1_23 : Pinj v1 2 3 1 := by
  intro k e h
  obtain ⟨a, b, c, d, rfl⟩ := E_surj e
  simp [Fin.sum_univ_two, tab, v1, E_alg, E_mul, E_add, E_eq_iff] at h
  funext l; fin_cases l <;> simp_all

lemma Pinj1_32 : Pinj v1 3 2 1 := by
  intro k e h
  obtain ⟨a, b, c, d, rfl⟩ := E_surj e
  simp [Fin.sum_univ_two, tab, v1, E_alg, E_mul, E_add, E_eq_iff] at h
  funext l; fin_cases l <;> simp_all

lemma Pinj1_33 : Pinj v1 3 3 1 := by
  intro k e h
  obtain ⟨a, b, c, d, rfl⟩ := E_surj e
  simp [Fin.sum_univ_two, tab, v1, E_alg, E_mul, E_add, E_eq_iff] at h
  funext l; fin_cases l <;> simp_all

lemma hinj1 (i j : Fin 4) : Pinj v1 i j (nn1 i j) := by
  fin_cases i <;> fin_cases j
  · exact Pinj_zero _ _ _
  · exact Pinj_zero _ _ _
  · exact Pinj_zero _ _ _
  · exact Pinj_zero _ _ _
  · exact Pinj_zero _ _ _
  · exact Pinj1_11
  · exact Pinj_zero _ _ _
  · exact Pinj1_13
  · exact Pinj_zero _ _ _
  · exact Pinj_zero _ _ _
  · exact Pinj1_22
  · exact Pinj1_23
  · exact Pinj_zero _ _ _
  · exact Pinj1_31
  · exact Pinj1_32
  · exact Pinj1_33

def Pcov (v : Fin 4 → A) (i j : Fin 4) (m : ℕ) : Prop :=
  ∀ u b : A, v i * u = b * v j → ∃ (k : Fin m → K) (e : A),
    v i * u = ∑ l : Fin m, algebraMap K A (k l) * tab i j l.val * v i + e * v j * v i

lemma Pcov_i0 (v : Fin 4 → A) (h0 : v 0 = 1) (j : Fin 4) : Pcov v 0 j 0 := by
  intro u b h
  exact ⟨fun l => l.elim0, b, by simp [h0] at h ⊢; exact h⟩

lemma Pcov_j0 (v : Fin 4 → A) (h0 : v 0 = 1) (i : Fin 4) : Pcov v i 0 0 := by
  intro u b _
  exact ⟨fun l => l.elim0, u, by simp [h0]; ring⟩

lemma v2_0 : v2 0 = 1 := by simp [v2, E_one]

lemma Pcov2_11 : Pcov v2 1 1 2 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨![u0, u2], E 0 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma Pcov2_22 : Pcov v2 2 2 1 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨![u0], E (2 * (u1 + u2)) 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma Pcov2_12 : Pcov v2 1 2 0 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨fun l => l.elim0, E u2 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma Pcov2_21 : Pcov v2 2 1 0 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨fun l => l.elim0, E (u1 + u2) 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma Pcov2_13 : Pcov v2 1 3 1 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨![u2], E 0 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma Pcov2_31 : Pcov v2 3 1 1 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨![u0], E 0 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma Pcov2_23 : Pcov v2 2 3 1 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨![u1 + u2], E 0 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma Pcov2_32 : Pcov v2 3 2 1 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨![u0], E 0 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma Pcov2_33 : Pcov v2 3 3 1 := by
  intro u b h
  obtain ⟨u0, u1, u2, u3, rfl⟩ := E_surj u
  obtain ⟨b0, b1, b2, b3, rfl⟩ := E_surj b
  simp [v2, E_mul, E_eq_iff] at h
  refine ⟨![u0], E 0 0 0 0, ?_⟩
  simp [Fin.sum_univ_two, tab, v2, E_alg, E_mul, E_add, E_eq_iff]
  all_goals first
    | exact h.1 | exact ⟨h.1, by ring⟩ | exact h.1.trans h.2.1.symm | exact ⟨h.2.1, by ring⟩
    | linear_combination (-(u1 + u2)) * K3

lemma hcov2 (i j : Fin 4) : Pcov v2 i j (nn2 i j) := by
  fin_cases i <;> fin_cases j
  · exact Pcov_i0 _ v2_0 _
  · exact Pcov_i0 _ v2_0 _
  · exact Pcov_i0 _ v2_0 _
  · exact Pcov_i0 _ v2_0 _
  · exact Pcov_j0 _ v2_0 _
  · exact Pcov2_11
  · exact Pcov2_12
  · exact Pcov2_13
  · exact Pcov_j0 _ v2_0 _
  · exact Pcov2_21
  · exact Pcov2_22
  · exact Pcov2_23
  · exact Pcov_j0 _ v2_0 _
  · exact Pcov2_31
  · exact Pcov2_32
  · exact Pcov2_33

def Phc (v : Fin 4 → A) (i j : Fin 4) (m : ℕ) : Prop :=
  ∀ l : Fin m, ∃ q, tab i j l.val * v i = q * v j

lemma Phc_zero (v : Fin 4 → A) (i j : Fin 4) : Phc v i j 0 := fun l => l.elim0

def HDA (v : Fin 4 → A) (i : Fin 4) : Prop :=
  ∀ a, (∀ s, s * v i = 0 → s * a = 0) → ∃ u, a = v i * u

lemma HDA_0 (v : Fin 4 → A) (h0 : v 0 = 1) : HDA v 0 := fun a _ => ⟨a, by simp [h0]⟩

lemma v1_0 : v1 0 = 1 := by simp [v1, E_one]

lemma Phc_v1_11 : Phc v1 1 1 2 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)

lemma Phc_v1_22 : Phc v1 2 2 2 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)

lemma Phc_v1_13 : Phc v1 1 3 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)

lemma Phc_v1_31 : Phc v1 3 1 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)

lemma Phc_v1_23 : Phc v1 2 3 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)

lemma Phc_v1_32 : Phc v1 3 2 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)

lemma Phc_v1_33 : Phc v1 3 3 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v1, E_mul, E_eq_iff]; done)

lemma hc_v1 (i j : Fin 4) : Phc v1 i j (nn1 i j) := by
  fin_cases i <;> fin_cases j
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_v1_11
  · exact Phc_zero _ _ _
  · exact Phc_v1_13
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_v1_22
  · exact Phc_v1_23
  · exact Phc_zero _ _ _
  · exact Phc_v1_31
  · exact Phc_v1_32
  · exact Phc_v1_33

lemma Phc_v2_11 : Phc v2 1 1 2 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)

lemma Phc_v2_22 : Phc v2 2 2 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)

lemma Phc_v2_13 : Phc v2 1 3 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)

lemma Phc_v2_31 : Phc v2 3 1 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)

lemma Phc_v2_23 : Phc v2 2 3 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)

lemma Phc_v2_32 : Phc v2 3 2 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)

lemma Phc_v2_33 : Phc v2 3 3 1 := by
  intro l; fin_cases l <;>
  first
  | (refine ⟨E 1 0 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 1 0 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)
  | (refine ⟨E 0 0 1 0, ?_⟩; simp [tab, v2, E_mul, E_eq_iff]; done)

lemma hc_v2 (i j : Fin 4) : Phc v2 i j (nn2 i j) := by
  fin_cases i <;> fin_cases j
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_v2_11
  · exact Phc_zero _ _ _
  · exact Phc_v2_13
  · exact Phc_zero _ _ _
  · exact Phc_zero _ _ _
  · exact Phc_v2_22
  · exact Phc_v2_23
  · exact Phc_zero _ _ _
  · exact Phc_v2_31
  · exact Phc_v2_32
  · exact Phc_v2_33

lemma HDA_v1_1 : HDA v1 1 := by
  intro a h
  obtain ⟨a0, a1, a2, a3, rfl⟩ := E_surj a
  have h0 := h (E 0 1 0 0) (by simp [v1, E_mul, E_zero, E_eq_iff]; try decide)
  simp [v1, E_mul, E_zero, E_eq_iff] at h0
  refine ⟨E a1 0 a3 0, ?_⟩
  simp [v1, E_mul, E_eq_iff]
  all_goals first
    | exact h0 | exact ⟨h0.1, h1.2, h0.2⟩
    | exact ⟨h0.1, by linear_combination h0.2.2 - a1 * K3⟩

lemma HDA_v1_2 : HDA v1 2 := by
  intro a h
  obtain ⟨a0, a1, a2, a3, rfl⟩ := E_surj a
  have h0 := h (E 0 0 1 0) (by simp [v1, E_mul, E_zero, E_eq_iff]; try decide)
  simp [v1, E_mul, E_zero, E_eq_iff] at h0
  refine ⟨E a2 a3 0 0, ?_⟩
  simp [v1, E_mul, E_eq_iff]
  all_goals first
    | exact h0 | exact ⟨h0.1, h1.2, h0.2⟩
    | exact ⟨h0.1, by linear_combination h0.2.2 - a1 * K3⟩

lemma HDA_v1_3 : HDA v1 3 := by
  intro a h
  obtain ⟨a0, a1, a2, a3, rfl⟩ := E_surj a
  have h0 := h (E 0 1 0 0) (by simp [v1, E_mul, E_zero, E_eq_iff]; try decide)
  simp [v1, E_mul, E_zero, E_eq_iff] at h0
  have h1 := h (E 0 0 1 0) (by simp [v1, E_mul, E_zero, E_eq_iff]; try decide)
  simp [v1, E_mul, E_zero, E_eq_iff] at h1
  refine ⟨E a3 0 0 0, ?_⟩
  simp [v1, E_mul, E_eq_iff]
  all_goals first
    | exact h0 | exact ⟨h0.1, h1.2, h0.2⟩
    | exact ⟨h0.1, by linear_combination h0.2.2 - a1 * K3⟩

lemma HDA_v2_1 : HDA v2 1 := by
  intro a h
  obtain ⟨a0, a1, a2, a3, rfl⟩ := E_surj a
  have h0 := h (E 0 1 0 0) (by simp [v2, E_mul, E_zero, E_eq_iff]; try decide)
  simp [v2, E_mul, E_zero, E_eq_iff] at h0
  refine ⟨E a1 0 a3 0, ?_⟩
  simp [v2, E_mul, E_eq_iff]
  all_goals first
    | exact h0 | exact ⟨h0.1, h1.2, h0.2⟩
    | exact ⟨h0.1, by linear_combination h0.2.2 - a1 * K3⟩

lemma HDA_v2_2 : HDA v2 2 := by
  intro a h
  obtain ⟨a0, a1, a2, a3, rfl⟩ := E_surj a
  have h0 := h (E 0 1 2 0) (by simp [v2, E_mul, E_zero, E_eq_iff]; try decide)
  simp [v2, E_mul, E_zero, E_eq_iff] at h0
  refine ⟨E a1 a3 0 0, ?_⟩
  simp [v2, E_mul, E_eq_iff]
  all_goals first
    | exact h0 | exact ⟨h0.1, h1.2, h0.2⟩
    | exact ⟨h0.1, by linear_combination h0.2.2 - a1 * K3⟩

lemma HDA_v2_3 : HDA v2 3 := by
  intro a h
  obtain ⟨a0, a1, a2, a3, rfl⟩ := E_surj a
  have h0 := h (E 0 1 0 0) (by simp [v2, E_mul, E_zero, E_eq_iff]; try decide)
  simp [v2, E_mul, E_zero, E_eq_iff] at h0
  have h1 := h (E 0 0 1 0) (by simp [v2, E_mul, E_zero, E_eq_iff]; try decide)
  simp [v2, E_mul, E_zero, E_eq_iff] at h1
  refine ⟨E a3 0 0 0, ?_⟩
  simp [v2, E_mul, E_eq_iff]
  all_goals first
    | exact h0 | exact ⟨h0.1, h1.2, h0.2⟩
    | exact ⟨h0.1, by linear_combination h0.2.2 - a1 * K3⟩

lemma hc_conv (v : Fin 4 → A) (i j : Fin 4) (c : A) (hq : ∃ q, c * v i = q * v j) :
    ∀ y ∈ OMA.Disp.N v i, c * y ∈ OMA.Disp.N v j := by
  intro y hy
  obtain ⟨q, hq⟩ := hq
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  exact Ideal.mem_span_singleton'.mpr ⟨t * q, by rw [mul_assoc, ← hq]; ring⟩

lemma hDA1 : ∀ i a, (∀ s, s * v1 i = 0 → s * a = 0) → ∃ u, a = v1 i * u := by
  intro i; fin_cases i
  · exact HDA_0 _ v1_0
  · exact HDA_v1_1
  · exact HDA_v1_2
  · exact HDA_v1_3

lemma hDA2 : ∀ i a, (∀ s, s * v2 i = 0 → s * a = 0) → ∃ u, a = v2 i * u := by
  intro i; fin_cases i
  · exact HDA_0 _ v2_0
  · exact HDA_v2_1
  · exact HDA_v2_2
  · exact HDA_v2_3

lemma cardlt : Fintype.card (∀ p : Fin 4 × Fin 4, Fin (nn2 p.1 p.2) → K) <
    Fintype.card (∀ p : Fin 4 × Fin 4, Fin (nn1 p.1 p.2) → K) := by
  simp only [Fintype.card_pi, cardK]
  decide

end OMA.Ex

namespace OMA.Ex

noncomputable def b1 : Module.Basis (Fin (Module.finrank K A)) K A := bas1.reindex (finCongr finrankA.symm)
noncomputable def b2 : Module.Basis (Fin (Module.finrank K A)) K A := bas2.reindex (finCongr finrankA.symm)

lemma b1_eq (i : Fin (Module.finrank K A)) : b1 i = v1 (finCongr finrankA i) := by
  simp [b1, bas1_eq]

lemma b2_eq (i : Fin (Module.finrank K A)) : b2 i = v2 (finCongr finrankA i) := by
  simp [b2, bas2_eq]

lemma homog_v1 (i : Fin 4) : ∃ (degree : ℕ) (p : P), p.IsHomogeneous degree ∧ Ideal.Quotient.mk I p = v1 i := by
  fin_cases i
  · exact ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, by simp [v1, ← E_one]⟩
  · exact ⟨1, MvPolynomial.X 0, MvPolynomial.isHomogeneous_X _ _, by simp [v1, ← E_x]⟩
  · exact ⟨1, MvPolynomial.X 1, MvPolynomial.isHomogeneous_X _ _, by simp [v1, ← E_y]⟩
  · exact ⟨2, MvPolynomial.X 0 * MvPolynomial.X 1,
      (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), by simp [v1, ← E_xy]⟩

lemma homog_v2 (i : Fin 4) : ∃ (degree : ℕ) (p : P), p.IsHomogeneous degree ∧ Ideal.Quotient.mk I p = v2 i := by
  fin_cases i
  · exact ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, by simp [v2, ← E_one]⟩
  · exact ⟨1, MvPolynomial.X 0, MvPolynomial.isHomogeneous_X _ _, by simp [v2, ← E_x]⟩
  · refine ⟨1, MvPolynomial.X 0 + MvPolynomial.X 1,
      (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _), ?_⟩
    show x + y = E 0 1 1 0
    rw [E_x, E_y, E_add]; simp
  · exact ⟨2, MvPolynomial.X 0 * MvPolynomial.X 1,
      (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), by simp [v2, ← E_xy]⟩

end OMA.Ex

open OMA.Ex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356416.main) := by
  intro h
  have h2 := h K 2 3 I ⟨J3_le, I_le⟩ ⟨ell, frob⟩ b1 b2
  have hb1 : S_mo_356416.IsHomogeneousBasisContainingOne I b1 :=
    ⟨⟨finCongr finrankA.symm 0, by rw [b1_eq]; simp [v1, E_one]⟩,
       fun i => by rw [b1_eq]; exact homog_v1 _⟩
  have hb2 : S_mo_356416.IsHomogeneousBasisContainingOne I b2 :=
    ⟨⟨finCongr finrankA.symm 0, by rw [b2_eq]; simp [v2, E_one]⟩,
       fun i => by rw [b2_eq]; exact homog_v2 _⟩
  obtain ⟨e⟩ := h2 ⟨hb1, hb2⟩
  have hc1 := fun i j (l : Fin (nn1 i j)) => hc_conv v1 i j _ (hc_v1 i j l)
  have hc2 := fun i j (l : Fin (nn2 i j)) => hc_conv v2 i j _ (hc_v2 i j l)
  exact OMA.Disp.final K (Module.finrank K A) finrankA (⇑b1) (⇑b2) v1 v2 b1_eq b2_eq hDA1 hDA2
    nn1 (fun i j l => tab i j l.val) hc1 hinj1
    nn2 (fun i j l => tab i j l.val) hc2 hcov2
    cardlt e
