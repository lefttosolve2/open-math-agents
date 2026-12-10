import OMAStatements.S_mo_377202

open OMA.S_mo_377202
open scoped BigOperators ComplexConjugate

def RR (F : ℂ → ℂ) : Prop := ∃ (n : ℕ) (p : Polynomial ℂ), ∀ t ≠ 0, t^n * F t = p.eval t

theorem RR.add {F G : ℂ → ℂ} (h : RR F) (k : RR G) : RR (fun t => F t + G t) := by
  obtain ⟨n,p,h⟩ := h
  obtain ⟨m,q,k⟩ := k
  refine ⟨n+m, Polynomial.X^m*p+Polynomial.X^n*q, fun t ht => ?_⟩
  simp [← h t ht, ← k t ht, pow_add]; ring

theorem RR.mul {F G : ℂ → ℂ} (h : RR F) (k : RR G) : RR (fun t => F t * G t) := by
  obtain ⟨n,p,h⟩ := h
  obtain ⟨m,q,k⟩ := k
  refine ⟨n+m, p*q, fun t ht => ?_⟩
  simp [← h t ht, ← k t ht, pow_add]; ring

theorem RR.c (c : ℂ) : RR (fun _ => c) := ⟨0, Polynomial.C c, by simp⟩

abbrev F4 := EuclideanSpace ℝ (Fin 4)
abbrev S4 := Metric.sphere (0 : F4) 1
abbrev T3 := Fin 3 → Circle
abbrev E3 := Fin 3 → ℤ
abbrev LR := AddMonoidAlgebra ℂ E3

noncomputable def nF (v : {v : F4 // v ≠ 0}) : S4 :=
  ⟨‖v.1‖⁻¹ • v.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩

theorem cnF : Continuous nF :=
  ((continuous_norm.comp continuous_subtype_val).inv₀ (fun v => norm_ne_zero_iff.mpr v.2)).smul
    continuous_subtype_val |>.subtype_mk _

theorem RR.sum {ι : Type} (s : Finset ι) (F : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, RR (F i)) : RR (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RR.c 0
  | @insert a s ha ih =>
    simpa [Finset.sum_insert, ha] using (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem RR.z0 {F : ℂ → ℂ} (hF : RR F)
    (hz : {t : ℂ | t ≠ 0 ∧ F t = 0}.Infinite) : ∀ t ≠ 0, F t = 0 := by
  obtain ⟨n,p,hp⟩ := hF
  have hv : p = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <| hz.mono fun t ht => by
    change p.eval t = 0; rw [← hp t ht.1, ht.2, mul_zero]
  intro t ht
  have h := hp t ht
  rw [hv, Polynomial.eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n ht)

theorem snF (v : S4) : ‖(v : F4)‖ = 1 := by simpa [Metric.mem_sphere] using v.2

noncomputable def nFam {X : Type*} [TopologicalSpace X] (H : C(X,F4)) (hn : ∀ x, H x ≠ 0) : C(X,S4) :=
  ⟨fun x => nF ⟨H x, hn x⟩, cnF.comp (H.continuous.subtype_mk _)⟩

noncomputable def mT (e : E3) (z : T3) : ℂ := ∏ j, ((z j : Circle) : ℂ) ^ (e j)

theorem mT_ne (e : E3) (z : T3) : mT e z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (Circle.coe_ne_zero _)

theorem mT_c (e : E3) : Continuous (mT e) :=
  continuous_finsetProd _ fun j _ =>
    (continuous_subtype_val.comp (continuous_apply j)).zpow₀ _ fun _ => Or.inl (Circle.coe_ne_zero _)

theorem cInf : (Set.range (fun z : Circle => (z : ℂ))).Infinite := by
  have : Infinite unitInterval := (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).to_subtype
  let g : unitInterval → Circle := fun t => ⟨⟨t, Real.sqrt (1-(t:ℝ)^2)⟩, by
    change dist _ (0:ℂ) = 1
    rw [dist_zero_right, Complex.norm_def, Complex.normSq_apply]
    have ht := t.2
    have hs := Real.sq_sqrt (show 0 ≤ 1-(t:ℝ)^2 by nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
    change Real.sqrt ((t:ℝ)*t + _ * _) = 1
    convert Real.sqrt_one using 2 <;> nlinarith⟩
  have : Infinite Circle := Infinite.of_injective g fun a b h => Subtype.ext (congrArg (fun z : Circle => (z:ℂ).re) h)
  exact Set.infinite_range_of_injective fun a b h => Subtype.ext (Complex.ext (congrArg Complex.re h) (congrArg Complex.im h))

noncomputable def wP (e : E3) : Polynomial ℤ :=
  Polynomial.C (e 0) + Polynomial.C (e 1) * Polynomial.X + Polynomial.C (e 2) * Polynomial.X^2

theorem wP_inj : Function.Injective wP := by
  intro a b h
  funext j
  have h0 := congrArg (fun p : Polynomial ℤ => p.eval 0) h
  have h1 := congrArg (fun p : Polynomial ℤ => p.eval 1) h
  have h2 := congrArg (fun p : Polynomial ℤ => p.eval (-1)) h
  simp [wP] at h0 h1 h2
  fin_cases j <;> dsimp <;> omega

theorem RR.eqC {F G : ℂ → ℂ} (hf : RR F) (hg : RR G)
    (h : ∀ z : Circle, F z = G z) : ∀ t ≠ 0, F t = G t := by
  have hz := (hf.add ((RR.c (-1)).mul hg)).z0 <| cInf.mono <| by
    rintro _ ⟨z,rfl⟩
    exact ⟨Circle.coe_ne_zero z, by simp [h z]⟩
  exact fun t ht => sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz t ht)

theorem RR.zp (n : ℤ) : RR (fun t : ℂ => t^n) := by
  cases n with
  | ofNat n => exact ⟨0, Polynomial.X^n, by simp⟩
  | negSucc n => exact ⟨n+1, 1, fun t ht => by simp [zpow_negSucc, ht]⟩

theorem minW (s : Finset E3) (hs : s.Nonempty) :
    ∃ k : ℤ, ∃ m ∈ s, ∀ e ∈ s, e ≠ m → (wP m).eval k < (wP e).eval k := by
  classical
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset (s.biUnion fun a => s.biUnion fun b => (wP a - wP b).roots.toFinset)
  have inj : Set.InjOn (fun e => (wP e).eval k) (s : Set E3) := fun a ha b hb hab => by
    by_contra h
    apply hk
    refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr (wP_inj.ne h))]
    simpa [Polynomial.IsRoot] using sub_eq_zero.mpr hab
  obtain ⟨m,hm,hmin⟩ := s.exists_min_image (fun e => (wP e).eval k) hs
  exact ⟨k, m, hm, fun e he hne => lt_of_le_of_ne (hmin e he) fun h => hne (inj hm he h).symm⟩

noncomputable def rS {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (t : ℂ) := ∑ i ∈ s, c i * t^(w i)

theorem rS_rep {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) : RR (rS s c w) :=
  RR.sum s _ fun i _ => (RR.c (c i)).mul (RR.zp (w i))

theorem crS {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (u : Circle) :
    conj (rS s c w u) = rS s (fun i => conj (c i)) (fun i => -w i) u := by
  have hc : conj (u:ℂ) = (u:ℂ)⁻¹ := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  simp [rS, map_zpow₀, hc, zpow_neg]

theorem rS_ne {ι : Type} (s : Finset ι) (a b : ι → ℂ) (w : ι → ℤ)
    (h : ∀ u : Circle, rS s a w u * conj (rS s a w u) + rS s b w u * conj (rS s b w u) = 1) :
    ∀ t ≠ 0, rS s a w t ≠ 0 ∨ rS s b w t ≠ 0 := by
  have he := ((rS_rep s a w).mul (rS_rep s (fun i => conj (a i)) (fun i => -w i))).add
    ((rS_rep s b w).mul (rS_rep s (fun i => conj (b i)) (fun i => -w i))) |>.eqC (RR.c 1)
    fun u => by simpa only [crS] using h u
  intro t ht
  have hz := he t ht
  by_contra! h0
  simpa [h0.1, h0.2] using hz

noncomputable def sS {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (m : ι) (t : ℂ) : ℂ :=
  ∑ i ∈ s, c i * t ^ (w i - w m).toNat

theorem sS_ne {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (m : ι)
    (h : ∀ i ∈ s, w m ≤ w i) {t : ℂ} (ht : t ≠ 0) : sS s c w m t = rS s c w t * t ^ (-w m) := by
  rw [rS, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (h i hi)), sub_eq_add_neg, zpow_add₀ ht]; ring

theorem sS0 {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (m : ι) (hm : m ∈ s)
    (h : ∀ i ∈ s, i ≠ m → w m < w i) : sS s c w m 0 = c m := by
  unfold sS; rw [Finset.sum_eq_single m] <;> simp_all

noncomputable def p4 (a b : ℂ) : F4 := WithLp.toLp 2 ![a.re, a.im, b.re, b.im]

theorem p4_ne {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : p4 a b ≠ 0 := fun hh => by
  have hz (i : Fin 4) := congrArg (fun v : F4 => v i) hh
  rcases h with ha | hb
  · exact ha (Complex.ext (hz 0) (hz 1))
  · exact hb (Complex.ext (hz 2) (hz 3))

theorem cp4 {X : Type*} [TopologicalSpace X] {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => p4 (a x) (b x) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> first | exact Complex.continuous_re.comp ha | exact Complex.continuous_im.comp ha | exact Complex.continuous_re.comp hb | exact Complex.continuous_im.comp hb

noncomputable def cT (z : T3) : Multiplicative E3 →* ℂ where
  toFun e := mT e.toAdd z
  map_one' := by change mT 0 z = 1; simp [mT]
  map_mul' _ _ := by simp [mT, Pi.add_apply, zpow_add₀ (Circle.coe_ne_zero _), Finset.prod_mul_distrib]

noncomputable def eT (z : T3) : LR →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ _ (cT z)

noncomputable def shT (k : ℤ) (z : T3) (u : Circle) : T3 := ![z 0 * u, z 1 * u ^ k, z 2 * u ^ (k^2)]

theorem mT_sh (e : E3) (k : ℤ) (z : T3) (u : Circle) :
    mT e (shT k z u) = mT e z * (u : ℂ) ^ ((wP e).eval k) := by
  simp [mT, shT, Fin.prod_univ_three, wP, mul_zpow, zpow_add₀ (Circle.coe_ne_zero u), ← zpow_mul, mul_comm, mul_left_comm, mul_assoc]

theorem p4_u {a b : ℂ} {v : S4} (h : p4 a b = (v : F4)) : a * conj a + b * conj b = 1 := by
  have hh := EuclideanSpace.norm_sq_eq (p4 a b)
  rw [show ‖p4 a b‖ = 1 by rw [h]; exact snF v] at hh
  simp [Fin.sum_univ_four, p4, Real.norm_eq_abs, sq_abs] at hh
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith

noncomputable def fC (s : Finset E3) (a : E3 → ℂ) (w : E3 → ℤ) (m : E3) (p : unitInterval × T3) :=
  sS s (fun e => a e * mT e p.2) w m ((1 : ℂ) - (p.1 : ℝ))

theorem fCc (s a w m) : Continuous (fC s a w m) :=
  continuous_finset_sum _ fun e _ => (continuous_const.mul ((mT_c e).comp continuous_snd)).mul (by fun_prop)

noncomputable def sT (s : Finset E3) (a : E3 → ℂ) (z : T3) := ∑ e ∈ s, a e * mT e z

theorem fC_ne (s : Finset E3) (a b : E3 → ℂ) (f : C(T3,S4)) (hf : ∀ z, p4 (sT s a z) (sT s b z) = (f z : F4))
    (k : ℤ) (m : E3) (hm : m ∈ s) (hl : ∀ e ∈ s, e ≠ m → (wP m).eval k < (wP e).eval k)
    (hc : a m ≠ 0 ∨ b m ≠ 0) (p : unitInterval × T3) :
    p4 (fC s a (fun e => (wP e).eval k) m p) (fC s b (fun e => (wP e).eval k) m p) ≠ 0 := by
  apply p4_ne
  unfold fC
  by_cases ht : (1:ℂ) - (p.1 : ℝ) = 0
  · simp only [ht, sS0 s _ _ m hm hl, mul_ne_zero_iff]
    exact hc.imp (fun h => ⟨h, mT_ne _ _⟩) (fun h => ⟨h, mT_ne _ _⟩)
  · let w := fun e => (wP e).eval k
    have hw : ∀ e ∈ s, w m ≤ w e := fun e he => if h : e = m then h ▸ le_rfl else (hl e he h).le
    rw [sS_ne s _ _ m hw ht, sS_ne s _ _ m hw ht]
    have h := rS_ne s (fun e => a e * mT e p.2) (fun e => b e * mT e p.2) w
      (fun u => by
        have rs (c : E3 → ℂ) : rS s (fun e => c e * mT e p.2) w u = sT s c (shT k p.2 u) := by
          simp [sT, rS, mT_sh, mul_assoc, w]
        rw [rs, rs]; exact p4_u (hf _)) _ ht
    exact h.imp (fun hn => mul_ne_zero hn (zpow_ne_zero _ ht)) (fun hn => mul_ne_zero hn (zpow_ne_zero _ ht))

noncomputable def gL (j : Fin 3) (n : ℤ) : LR := AddMonoidAlgebra.single (fun i => if i=j then n else 0) 1

noncomputable def vL : Fin 3 ⊕ Fin 3 → LR :=
  Sum.elim (fun j => (2:ℂ)⁻¹ • (gL j 1 + gL j (-1))) (fun j => (2*Complex.I)⁻¹ • (gL j 1 - gL j (-1)))

theorem evL (z : T3) (j : Fin 3 ⊕ Fin 3) : eT z (vL j) = (trigPoint z j : ℂ) := by
  have eg (j : Fin 3) (n : ℤ) : eT z (gL j n) = (z j : ℂ)^n := by
    rw [gL, eT, AddMonoidAlgebra.lift_single, one_smul]
    change mT _ z = _
    rw [mT, Finset.prod_eq_single j]
    · simp
    · intro _ _ hb; simp [hb]
    · simp
  cases j with
  | inl j =>
    simp only [vL, Sum.elim_inl, trigPoint, map_smul, map_add, eg, zpow_one, zpow_neg_one, smul_eq_mul]
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]; apply Complex.ext <;> simp <;> ring
  | inr j =>
    simp only [vL, Sum.elim_inr, trigPoint, map_smul, map_sub, eg, zpow_one, zpow_neg_one, smul_eq_mul]
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]; field_simp; apply Complex.ext <;> simp <;> ring

noncomputable def pL (p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) : LR :=
  MvPolynomial.eval₂ ((algebraMap ℂ LR).comp Complex.ofRealHom) vL p

theorem epL (z : T3) (p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) :
    eT z (pL p) = (MvPolynomial.eval (trigPoint z) p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pL, eT, AddMonoidAlgebra.lift_single, mT]
  | add p q hp hq => simpa [pL, MvPolynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp => simpa [pL, MvPolynomial.eval₂_mul, evL] using congrArg₂ (·*·) hp (evL z j)

theorem esT (z : T3) (p : LR) (s : Finset E3) (hs : p.coeff.support ⊆ s) : eT z p = sT s p.coeff z := by
  classical
  change (∑ e ∈ p.coeff.support, p.coeff e * mT e z) = _
  exact Finset.sum_subset hs fun _ _ hn => by simp [Finsupp.notMem_support_iff.mp hn]

theorem psP (P : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) (f : C(T3,S4))
    (hf : ∀ z i, (f z : F4) i = MvPolynomial.eval (trigPoint z) (P i)) :
    ∃ (s : Finset E3) (a b : E3 → ℂ), (∀ e ∈ s, a e ≠ 0 ∨ b e ≠ 0) ∧ ∀ z, p4 (sT s a z) (sT s b z) = (f z : F4) := by
  classical
  let A := pL (P 0) + Complex.I • pL (P 1)
  let B := pL (P 2) + Complex.I • pL (P 3)
  let s := A.coeff.support ∪ B.coeff.support
  refine ⟨s, A.coeff, B.coeff, fun e he => by simpa [s, Finsupp.mem_support_iff] using he, fun z => ?_⟩
  rw [← esT z A s Finset.subset_union_left, ← esT z B s Finset.subset_union_right]
  apply WithLp.ofLp_injective; funext i
  fin_cases i <;> simp [A, B, p4, epL, ← hf, Complex.I_mul_re, Complex.I_mul_im]

theorem endC (a b : ℂ) (m : E3) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (H : C(unitInterval × T3, F4)) (v : F4),
      (∀ p, H p ≠ 0) ∧ (∀ z, H (0,z) = p4 (a * mT m z) (b * mT m z)) ∧ (∀ z, H (1,z) = v) := by
  let t : unitInterval × T3 → ℂ := fun p => ((p.1 : ℝ) : ℂ)
  let L (c d : ℂ) (p : unitInterval × T3) := (1 - t p) * (c * mT m p.2) + t p * d
  have hm : Continuous (fun p : unitInterval × T3 => mT m p.2) := (mT_c m).comp continuous_snd
  have hL (c d : ℂ) : Continuous (L c d) := by dsimp [L, t]; fun_prop
  rcases hab with ha | hb
  · refine ⟨⟨_, cp4 (hL a 0) (hL b 1)⟩, p4 0 1, fun p => p4_ne ?_, fun z => by simp [L, t], fun z => by simp [L, t]⟩
    by_cases h : t p = 1
    · exact Or.inr (by simp [L, h])
    · exact Or.inl (by simpa [L] using mul_ne_zero (sub_ne_zero.mpr (Ne.symm h)) (mul_ne_zero ha (mT_ne m p.2)))
  · refine ⟨⟨_, cp4 (hL a 1) (hL b 0)⟩, p4 1 0, fun p => p4_ne ?_, fun z => by simp [L, t], fun z => by simp [L, t]⟩
    by_cases h : t p = 1
    · exact Or.inl (by simp [L, h])
    · exact Or.inr (by simpa [L] using mul_ne_zero (sub_ne_zero.mpr (Ne.symm h)) (mul_ne_zero hb (mT_ne m p.2)))

theorem OMA.solution : type_of% @OMA.S_mo_377202.main := by
  intro P f hf
  obtain ⟨s,a,b,hc,hr⟩ := psP P f hf
  have hne : s.Nonempty := by
    by_contra h
    have hz := p4_u (hr (fun _ => 1))
    simp [Finset.not_nonempty_iff_eq_empty.mp h, sT] at hz
  obtain ⟨k,m,hm,hl⟩ := minW s hne
  let w := fun e => (wP e).eval k
  let H : C(unitInterval × T3, F4) := ⟨fun p => p4 (fC s a w m p) (fC s b w m p), cp4 (fCc s a w m) (fCc s b w m)⟩
  obtain ⟨J,v,jn,j0,j1⟩ := endC (a m) (b m) m (hc m hm)
  let G := nFam H (fC_ne s a b f hr k m hm hl (hc m hm))
  let K := nFam J jn
  let g : C(T3,S4) := ⟨fun z => G (1,z), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have u : f.Homotopic g := ⟨{
    toContinuousMap := G
    map_zero_left := fun x => Subtype.ext <| by
      change ‖H (0,x)‖⁻¹ • H (0,x) = _
      have h0 : H (0,x) = (f x : F4) := by simpa [H, fC, sS, sT] using hr x
      simp [h0, snF]
    map_one_left := fun _ => rfl }⟩
  have wH : g.Homotopic (ContinuousMap.const _ (K (1,(1:T3)))) := ⟨{
    toContinuousMap := K
    map_zero_left := fun z => by apply congrArg nF; apply Subtype.ext; change J (0, z) = H (1, z); rw [j0 z]; simp [H, fC, sS0 s _ w m hm hl]
    map_one_left := fun z => congrArg nF <| Subtype.ext <| (j1 z).trans (j1 1).symm }⟩
  exact ⟨K (1,(1:T3)), u.trans wH⟩
