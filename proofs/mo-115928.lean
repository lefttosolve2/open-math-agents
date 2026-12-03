import OMAStatements.S_mo_115928

open OMA.S_mo_115928

private lemma descendCharacter {M C : Type} [CommGroup M] [CommGroup C]
    (P E : M →* C) (Z : Subgroup C) (B : Subgroup Z) (T : Subgroup C)
    (hZ : Z ≤ P.range)
    (hRoot : ∀ w, P w ∈ Z → E w ∈ T)
    (hKernel : ∀ w, P w = 1 → E w = 1)
    (hB : ∀ b : Z, b ∈ B → ∃ w, P w = b.1 ∧ E w = 1) :
    ∃ F : (Z ⧸ B) →* T, ∀ (a : Z) (w : M), P w = a.1 →
      (F (QuotientGroup.mk a) : C) = E w := by
  classical
  have hpre (x : Z) : ∃ w, P w = x.1 := hZ x.2
  choose rep hrep using hpre
  have invariant (x y : M) (h : P x = P y) : E x = E y := by
    apply div_eq_one.mp
    rw [← map_div]
    apply hKernel
    rw [map_div, h, div_self']
  let f : Z →* T :=
    { toFun := fun x => ⟨E (rep x), hRoot _ (hrep x ▸ x.2)⟩
      map_one' := by
        apply Subtype.ext
        exact (invariant (rep 1) 1 ((hrep 1).trans (map_one P).symm)).trans (map_one E)
      map_mul' := by
        intro x y
        apply Subtype.ext
        exact (invariant (rep (x*y)) (rep x * rep y) (by
          rw [hrep, map_mul, hrep, hrep]; rfl)).trans (map_mul E _ _) }
  have hfe (x : Z) (w : M) (hw : P w = x.1) : (f x : C) = E w :=
    invariant _ _ ((hrep x).trans hw.symm)
  have hkill : B ≤ f.ker := by
    intro b hb
    obtain ⟨w, hw, he⟩ := hB b hb
    exact MonoidHom.mem_ker.mpr (Subtype.ext ((hfe _ _ hw).trans he))
  exact ⟨QuotientGroup.lift B f hkill, fun a w h => hfe a w h⟩

private theorem obstructionFramework : Framework := by
  classical
  intro k K _ _ _ _ _ _ σ hgen p r t hp hdeg hr ht hbase hfull
  let N := liftedNorm k K
  let D := difference σ
  let P := productPower (K := K) p r t
  let Z := cycles k K p r t
  let A := powerSubgroup (K := K) p r t
  let B : Subgroup Z := (boundary σ p r t).comap Z.subtype
  have coeDiff (x : Kˣ) : (D x : K) = (x : K) / σ x := by simp [D, difference]
  have hND (x : Kˣ) : N (D x) = 1 := by
    apply Units.ext
    change algebraMap k K (Algebra.norm k (D x : K)) = 1
    rw [coeDiff, div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_eq_of_algEquiv σ, mul_inv_cancel₀, map_one]
    exact (Algebra.norm_ne_zero_iff).mpr (Units.ne_zero x)
  have hmem (x : radical σ p r t) : D x ∈ Z :=
    ⟨x.2, MonoidHom.mem_ker.mpr (hND x)⟩
  let δ₀ : radical σ p r t →* Z := (D.domRestrict _).codRestrict Z hmem
  let δ := (QuotientGroup.mk' B).comp δ₀
  have hδ (x : radical σ p r t) (z : Z) (hz : z.1 = D x) :
      δ x = QuotientGroup.mk z := by
    change QuotientGroup.mk (δ₀ x) = QuotientGroup.mk z
    congr 1
    exact Subtype.ext hz.symm
  have hsurj : Function.Surjective δ := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨hz, hn⟩ := z.2
    have hN : Algebra.norm k ((z : Kˣ) : K) = 1 := by
      apply (algebraMap k K).injective
      have h := congrArg (fun u : Kˣ => (u : K)) (MonoidHom.mem_ker.mp hn)
      simpa [N, liftedNorm] using h
    obtain ⟨x, hx⟩ := groupCohomology.exists_div_of_norm_eq_one hgen hN
    have hx' : D x = z.1 := Units.ext ((coeDiff x).trans hx)
    exact ⟨⟨x, show D x ∈ A from hx' ▸ hz⟩, hδ _ _ hx'.symm⟩
  have normRoot (z : Kˣ) (hz : z ^ (p^r) = 1) : N z = z^p := by
    obtain ⟨a, ha⟩ := hbase z hz
    apply Units.ext
    change algebraMap k K (Algebra.norm k (z : K)) = (z : K)^p
    rw [← ha, Algebra.norm_algebraMap, hdeg, map_pow]
  have rootExp (z : Kˣ) : z ∈ roots (K := K) (p^r) → z ^ (p^r) = 1 := fun hz => hz
  have equation (w : Kˣ × roots (K := K) (p^r)) (hn : N (P w) = 1) :
      (N w.1)^(p^t) * (w.2.1)^p = 1 := by
    change N (w.1^(p^t) * w.2.1) = 1 at hn
    simpa only [map_mul, map_pow, normRoot _ (rootExp _ w.2.2)] using hn
  have cancelRoots (a b : Kˣ) (ha : a*b = 1) (j : ℕ) (hb : b^j = 1) :
      a^j = 1 := by
    have h := congrArg (fun w : Kˣ => w^j) ha
    simpa only [mul_pow, hb, mul_one, one_pow] using h
  have liftRoot (w : Kˣ × roots (K := K) (p^r)) (hn : N (P w) = 1) :
      (N w.1)^(p^r) = 1 := by
    have h := equation w hn
    have hζ : ((w.2.1)^p)^(p^r) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, rootExp _ w.2.2, one_pow]
    exact hfull _ (t+r) (by rw [pow_add, pow_mul]; exact cancelRoots _ _ h _ hζ)
  have inputRoot (w : Kˣ × roots (K := K) (p^r)) (hw : P w = 1) :
      w.1^(p^r) = 1 := by
    exact hfull _ (t+r) (by
      rw [pow_add, pow_mul]
      exact cancelRoots _ _ hw _ (rootExp _ w.2.2))
  have epow (a : Kˣ) (s : ℕ) (hs : 0 < s) :
      (a^(p^(s-1)))^p = a^(p^s) := by
    rw [← pow_mul, ← pow_succ]
    congr 2
    omega
  have powStep (s : ℕ) (hs : 0 < s) : p * p^(s-1) = p^s := by
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  let E₁ : (Kˣ × roots (K := K) (p^r)) →* Kˣ :=
    (powMonoidHom (p^(r-1))).comp (N.comp (MonoidHom.fst _ _))
  let E₂ : (Kˣ × roots (K := K) (p^r)) →* Kˣ :=
    ((roots (K := K) (p^r)).subtype.comp (MonoidHom.snd _ _)) *
      (powMonoidHom (p^(t-1))).comp (N.comp (MonoidHom.fst _ _))
  let E₃ : (Kˣ × roots (K := K) (p^r)) →* Kˣ :=
    (roots (K := K) (p^r)).subtype.comp (MonoidHom.snd _ _)
  have E₁v (w : Kˣ × roots (K := K) (p^r)) : E₁ w = (N w.1)^(p^(r-1)) := rfl
  have E₂v (w : Kˣ × roots (K := K) (p^r)) : E₂ w = w.2.1 * (N w.1)^(p^(t-1)) := rfl
  have E₃v (w : Kˣ × roots (K := K) (p^r)) : E₃ w = w.2.1 := rfl
  have common (b : Z) (hb : b ∈ B) :
      ∃ w, P w = b.1 ∧ E₁ w = 1 ∧ E₂ w = 1 ∧ E₃ w = 1 := by
    obtain ⟨v, hv, he⟩ := (show b.1 ∈ A.map D from hb)
    obtain ⟨w, hw⟩ := (show v ∈ P.range from hv)
    refine ⟨(D w.1, 1), ?_, ?_, ?_, rfl⟩
    · change (D w.1)^(p^t) * 1 = b.1
      have hz : D w.2.1 = 1 := by
        obtain ⟨y, hy⟩ := hbase _ (rootExp _ w.2.2)
        apply Units.ext
        rw [coeDiff]
        change (w.2.1 : K) / σ (w.2.1 : K) = 1
        have hz' : σ (w.2.1 : K) = (w.2.1 : K) := by rw [← hy, AlgEquiv.commutes]
        rw [hz', div_self (Units.ne_zero w.2.1)]
      rw [← he, ← hw]
      change (D w.1)^(p^t) * 1 = D (w.1^(p^t) * w.2.1)
      rw [map_mul, map_pow, hz]
    · simp [E₁v, hND]
    · simp [E₂v, hND]
  obtain ⟨sN, hsN⟩ := descendCharacter P E₁ Z B (roots p) inf_le_left
    (by
      intro w hw
      change (E₁ w)^p = 1
      rw [E₁v, epow _ _ hr]
      exact liftRoot _ (MonoidHom.mem_ker.mp hw.2))
    (by
      intro w hw
      rw [E₁v, normRoot _ (inputRoot w hw), ← pow_mul, powStep _ hr]
      exact inputRoot w hw)
    (by
      intro b hb
      obtain ⟨w, hw, he, _, _⟩ := common b hb
      exact ⟨w, hw, he⟩)
  obtain ⟨sMixed, hsMixed⟩ := descendCharacter P E₂ Z B (roots p) inf_le_left
    (by
      intro w hw
      change (E₂ w)^p = 1
      rw [E₂v, mul_pow, epow _ _ ht, mul_comm]
      exact equation _ (MonoidHom.mem_ker.mp hw.2))
    (by
      intro w hw
      rw [E₂v, normRoot _ (inputRoot w hw), ← pow_mul, powStep _ ht, mul_comm]
      exact hw)
    (by
      intro b hb
      obtain ⟨w, hw, _, he, _⟩ := common b hb
      exact ⟨w, hw, he⟩)
  refine ⟨B, δ, sN, sMixed, (fun x => Iff.rfl), hsurj, hδ, ?_, ?_⟩
  · intro x a z hx
    have h := hδ x (δ₀ x) rfl
    exact ⟨h ▸ hsN (δ₀ x) (a,z) hx.symm, h ▸ hsMixed (δ₀ x) (a,z) hx.symm⟩
  · intro hrt
    have powerTrivial (v : Kˣ) (hv : v^(p^r) = 1) : v^(p^t) = 1 := by
      rw [show t = r + (t-r) by omega, pow_add, pow_mul, hv, one_pow]
    obtain ⟨sK, hsK⟩ := descendCharacter P E₃ Z B (roots p) inf_le_left
      (by
        intro w hw
        change (E₃ w)^p = 1
        rw [E₃v]
        have h := equation w (MonoidHom.mem_ker.mp hw.2)
        rwa [powerTrivial _ (liftRoot _ (MonoidHom.mem_ker.mp hw.2)), one_mul] at h)
      (by
        intro w hw
        change w.1^(p^t) * w.2.1 = 1 at hw
        rwa [powerTrivial _ (inputRoot _ hw), one_mul] at hw)
      (by
        intro b hb
        obtain ⟨w, hw, _, _, he⟩ := common b hb
        exact ⟨w, hw, he⟩)
    refine ⟨sK, fun x a z hx => ?_⟩
    have h := hδ x (δ₀ x) rfl
    exact h ▸ hsK (δ₀ x) (a,z) hx.symm

private theorem nonmaximalTwist : NonmaximalObstruction := by
  intro k K _ _ _ _ p r t hdeg hr ht ξ hξ hnξ hb a z
  have hξt : ξ^(p^t) = 1 := by
    have he : p^t = p^(r+1) * p^(t-(r+1)) := by
      rw [← pow_add, show r+1+(t-(r+1)) = t by omega]
    rw [he, pow_mul, hξ, one_pow]
  have hn : liftedNorm k K ξ = ξ^p := by
    obtain ⟨y, hy⟩ := hb
    apply Units.ext
    change algebraMap k K (Algebra.norm k (ξ : K)) = (ξ : K)^p
    rw [← hy, Algebra.norm_algebraMap, hdeg, map_pow]
  have hr' : p * p^(r-1) = p^r := by
    rw [← pow_succ', show r-1+1 = r by omega]
  refine ⟨by rw [mul_pow, hξt, mul_one], ?_⟩
  intro he
  rw [map_mul, mul_pow, hn, ← pow_mul, hr'] at he
  exact hnξ (mul_left_cancel (he.trans (mul_one _).symm))

theorem OMA.solution : type_of% @OMA.S_mo_115928.main := by
  exact ⟨obstructionFramework, nonmaximalTwist⟩
