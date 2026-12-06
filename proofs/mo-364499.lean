import OMAStatements.S_mo_364499

namespace OMA.S_mo_364499.Aux

open scoped ContDiff Topology
open Filter

abbrev D := Domain
abbrev K := Codomain
abbrev S := puncturedDomain

abbrev L1 := Domain →L[ℝ] Codomain
noncomputable instance i1n : NormedAddCommGroup L1 := ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance i1s : NormedSpace ℝ L1 := ContinuousLinearMap.toNormedSpace
abbrev L2 := Domain →L[ℝ] L1
noncomputable instance i2n : NormedAddCommGroup L2 := ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance i2s : NormedSpace ℝ L2 := ContinuousLinearMap.toNormedSpace
abbrev L3 := Domain →L[ℝ] L2
noncomputable instance i3n : NormedAddCommGroup L3 := ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance i3s : NormedSpace ℝ L3 := ContinuousLinearMap.toNormedSpace
abbrev L4 := Domain →L[ℝ] L3
noncomputable instance i4n : NormedAddCommGroup L4 := ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance i4s : NormedSpace ℝ L4 := ContinuousLinearMap.toNormedSpace

lemma S_open : IsOpen S := by
  show IsOpen puncturedDomain; unfold puncturedDomain; exact isOpen_compl_singleton

lemma line_ev {y : D} (_hy : y ∈ S) (z : D) (t0 : ℝ) (h0 : y + t0 • z ∈ S) :
    ∀ᶠ t in 𝓝 t0, y + t • z ∈ S := by
  have hc : Continuous (fun t : ℝ => y + t • z) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (S_open.mem_nhds h0)

lemma line_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : D → X} {g' : D →L[ℝ] X} {y z : D} {t : ℝ}
    (hg : HasFDerivAt g g' (y + t • z)) :
    HasDerivAt (fun s : ℝ => g (y + s • z)) (g' z) t := by
  have hl : HasDerivAt (fun s : ℝ => y + s • z) z t := by
    simpa using ((hasDerivAt_id t).smul_const z).const_add y
  exact hg.comp_hasDerivAt t hl

lemma hd_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : ℝ → X →L[ℝ] Y} {c' : X →L[ℝ] Y} {t : ℝ} (u : X)
    (h : HasDerivAt c c' t) : HasDerivAt (fun s => c s u) (c' u) t := by
  simpa using h.clm_apply (hasDerivAt_const t u)

variable {f : D → (D →L[ℝ] K)}

lemma cd0 (hf : ContDiffOn ℝ ∞ f S) {y : D} (hy : y ∈ S) : ContDiffAt ℝ ∞ f y :=
  hf.contDiffAt (S_open.mem_nhds hy)

lemma cd1 (hf : ContDiffOn ℝ ∞ f S) {y : D} (hy : y ∈ S) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  (cd0 hf hy).fderiv_right (by simp)

lemma cd2 (hf : ContDiffOn ℝ ∞ f S) {y : D} (hy : y ∈ S) :
    ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) y :=
  (cd1 hf hy).fderiv_right (by simp)

lemma hf0 (hf : ContDiffOn ℝ ∞ f S) {y : D} (hy : y ∈ S) :
    HasFDerivAt f (fderiv ℝ f y) y :=
  ((cd0 hf hy).differentiableAt (by simp)).hasFDerivAt

lemma hf1 (hf : ContDiffOn ℝ ∞ f S) {y : D} (hy : y ∈ S) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
  ((cd1 hf hy).differentiableAt (by simp)).hasFDerivAt

lemma hf2 (hf : ContDiffOn ℝ ∞ f S) {y : D} (hy : y ∈ S) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y) y :=
  ((cd2 hf hy).differentiableAt (by simp)).hasFDerivAt

lemma sym1 (hf : ContDiffOn ℝ ∞ f S) {y : D} (hy : y ∈ S) (a b : D) :
    fderiv ℝ (fderiv ℝ f) y a b = fderiv ℝ (fderiv ℝ f) y b a :=
  ((cd0 hf hy).isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out)).eq a b

lemma sym2 (hf : ContDiffOn ℝ ∞ f S) {y : D} (hy : y ∈ S) (a b : D) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y a b = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y b a :=
  ((cd1 hf hy).isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out)).eq a b

lemma deriv_zero_of_ev {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : ℝ → X} {a : X} {t0 : ℝ} (h : φ =ᶠ[𝓝 t0] fun _ => 0)
    (hd : HasDerivAt φ a t0) : a = 0 := by
  have h2 : HasDerivAt φ 0 t0 := (hasDerivAt_const t0 (0:X)).congr_of_eventuallyEq h
  exact hd.unique h2

lemma deriv_ev_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ φ1 : ℝ → X} {t0 : ℝ} (h : φ =ᶠ[𝓝 t0] fun _ => 0)
    (hd : ∀ᶠ t in 𝓝 t0, HasDerivAt φ (φ1 t) t) : φ1 =ᶠ[𝓝 t0] fun _ => 0 := by
  have h' : ∀ᶠ t in 𝓝 t0, φ =ᶠ[𝓝 t] fun _ => 0 := h.eventually_nhds
  filter_upwards [h', hd] with t ht hdt
  exact deriv_zero_of_ev ht hdt

noncomputable abbrev Bf (f : D → (D →L[ℝ] K)) := fderiv ℝ f
noncomputable abbrev Cf (f : D → (D →L[ℝ] K)) := fderiv ℝ (fderiv ℝ f)
noncomputable abbrev Ef (f : D → (D →L[ℝ] K)) := fderiv ℝ (fderiv ℝ (fderiv ℝ f))

lemma dA (hf : ContDiffOn ℝ ∞ f S) {y z : D} {t : ℝ} (h : y + t • z ∈ S) (u : D) :
    HasDerivAt (fun s : ℝ => f (y + s • z) u) (Bf f (y + t • z) z u) t :=
  hd_apply u (line_deriv (hf0 hf h))

lemma dB (hf : ContDiffOn ℝ ∞ f S) {y z : D} {t : ℝ} (h : y + t • z ∈ S) (u v : D) :
    HasDerivAt (fun s : ℝ => Bf f (y + s • z) u v) (Cf f (y + t • z) z u v) t :=
  hd_apply v (hd_apply u (line_deriv (hf1 hf h)))

lemma dC (hf : ContDiffOn ℝ ∞ f S) {y z : D} {t : ℝ} (h : y + t • z ∈ S) (a u v : D) :
    HasDerivAt (fun s : ℝ => Cf f (y + s • z) a u v) (Ef f (y + t • z) z a u v) t :=
  hd_apply v (hd_apply u (hd_apply a (line_deriv (hf2 hf h))))

lemma at0 (y z : D) : y + (0:ℝ) • z = y := by simp

/-- vanishing near the base point along a line -/
lemma ev_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {y : D} (hy : y ∈ S) (z : D)
    {g : D → X} (hg : ∀ w ∈ S, g w = 0) : (fun s : ℝ => g (y + s • z)) =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [line_ev hy z 0 (by simpa using hy)] with s hs
  exact hg _ hs

variable (hf : ContDiffOn ℝ ∞ f S)
  (hiso : ∀ x ∈ S, Isometry (f x) ∧
        (∀ i : Fin 4, (fderivWithin ℝ f S x (EuclideanSpace.single i 1)) x = 0))
include hf hiso

omit hf in
lemma F0 {y : D} (hy : y ∈ S) (u w : D) : inner ℝ (f y u) (f y w) = inner ℝ u w := by
  have hn : ∀ v, ‖f y v‖ = ‖v‖ := (hiso y hy).1.norm_map_of_map_zero (map_zero _)
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, hn, hn, hn]

omit hf in
lemma F1 {y : D} (hy : y ∈ S) (v : D) : Bf f y v y = 0 := by
  have h := (hiso y hy).2
  rw [fderivWithin_of_isOpen S_open hy] at h
  have hv := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v
  rw [← hv]
  simp [map_sum, h]

omit hiso in
lemma Bsym_of {y : D} (hy : y ∈ S) (z v : D) (H : ∀ w ∈ S, Bf f w v w = 0) :
    Cf f y z v y + Bf f y v z = 0 := by
  have h0 : y + (0:ℝ) • z ∈ S := by simpa using hy
  have hl : HasDerivAt (fun s : ℝ => y + s • z) z 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const z).const_add y
  have h1 := (hd_apply v (line_deriv (hf1 hf h0))).clm_apply hl
  simp only [at0] at h1
  have := deriv_zero_of_ev (ev_line hy z (g := fun w => Bf f w v w) H) h1
  simpa using this

lemma F2 {y : D} (hy : y ∈ S) (u v : D) : Bf f y u v = Bf f y v u := by
  have H : ∀ w ∈ S, ∀ v, Bf f w v w = 0 := fun w hw v => F1 hiso hw v
  have h1 := Bsym_of hf hy v u (fun w hw => H w hw u)
  have h2 := Bsym_of hf hy u v (fun w hw => H w hw v)
  have h3 := sym1 hf hy u v
  have : Cf f y v u y = Cf f y u v y := by simp only [Cf]; rw [h3]
  rw [this] at h1
  have := h1.trans h2.symm
  simpa using this

omit hf hiso in
lemma vanish {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {y : D} (hy : y ∈ S) (z : D)
    {g : D → X} (hg : ∀ w ∈ S, g w = 0) {a : X}
    (hd : HasDerivAt (fun s : ℝ => g (y + s • z)) a 0) : a = 0 :=
  deriv_zero_of_ev (ev_line hy z hg) hd

lemma Csym23 {y : D} (hy : y ∈ S) (z u v : D) : Cf f y z u v = Cf f y z v u := by
  have h0 : y + (0:ℝ) • z ∈ S := by simpa using hy
  have hd := (dB hf h0 u v).sub (dB hf h0 v u)
  have := vanish hy z (g := fun w => Bf f w u v - Bf f w v u)
    (fun w hw => by simp [F2 hf hiso hw u v]) hd
  simp only [at0] at this
  exact sub_eq_zero.mp this

omit hiso in
lemma Csym12 {y : D} (hy : y ∈ S) (z u v : D) : Cf f y z u v = Cf f y u z v := by
  simp only [Cf]; rw [sym1 hf hy z u]

lemma Esym34 {y : D} (hy : y ∈ S) (a b c d : D) : Ef f y a b c d = Ef f y a b d c := by
  have h0 : y + (0:ℝ) • a ∈ S := by simpa using hy
  have hd := (dC hf h0 b c d).sub (dC hf h0 b d c)
  have := vanish hy a (g := fun w => Cf f w b c d - Cf f w b d c)
    (fun w hw => sub_eq_zero.mpr (Csym23 hf hiso hw b c d)) hd
  simp only [at0] at this
  exact sub_eq_zero.mp this

omit hiso in
lemma Esym23 {y : D} (hy : y ∈ S) (a b c d : D) : Ef f y a b c d = Ef f y a c b d := by
  have h0 : y + (0:ℝ) • a ∈ S := by simpa using hy
  have hd := (dC hf h0 b c d).sub (dC hf h0 c b d)
  have := vanish hy a (g := fun w => Cf f w b c d - Cf f w c b d)
    (fun w hw => sub_eq_zero.mpr (Csym12 hf hw b c d)) hd
  simp only [at0] at this
  exact sub_eq_zero.mp this

omit hiso in
lemma Esym12 {y : D} (hy : y ∈ S) (a b c d : D) : Ef f y a b c d = Ef f y b a c d := by
  simp only [Ef]; rw [sym2 hf hy a b]

lemma F5 {y : D} (hy : y ∈ S) (u v w : D) : inner ℝ (Bf f y u v) (f y w) = 0 := by
  have key : ∀ u v w : D, inner ℝ (Bf f y u v) (f y w) + inner ℝ (Bf f y u w) (f y v) = 0 := by
    intro u v w
    have h0 : y + (0:ℝ) • u ∈ S := by simpa using hy
    have hd := ((dA hf h0 v).inner ℝ (dA hf h0 w)).sub_const (inner ℝ v w)
    have := vanish hy u (g := fun x => inner ℝ (f x v) (f x w) - inner ℝ v w)
      (fun x hx => by simp [F0 hiso hx]) hd
    simp only [at0] at this
    have := real_inner_comm (f y v) (Bf f y u w)
    linarith
  have a2 : inner ℝ (Bf f y u w) (f y v) = inner ℝ (Bf f y w u) (f y v) := by rw [F2 hf hiso hy]
  have a4 : inner ℝ (Bf f y w v) (f y u) = inner ℝ (Bf f y v w) (f y u) := by rw [F2 hf hiso hy]
  have a6 : inner ℝ (Bf f y v u) (f y w) = inner ℝ (Bf f y u v) (f y w) := by rw [F2 hf hiso hy]
  have a1 := key u v w
  have a3 := key w u v
  have a5 := key v w u
  linarith

lemma F6 {y : D} (hy : y ∈ S) (z u v w : D) :
    inner ℝ (Cf f y z u v) (f y w) + inner ℝ (Bf f y u v) (Bf f y z w) = 0 := by
  have h0 : y + (0:ℝ) • z ∈ S := by simpa using hy
  have hd := (dB hf h0 u v).inner ℝ (dA hf h0 w)
  have := vanish hy z (g := fun x => inner ℝ (Bf f x u v) (f x w))
    (fun x hx => F5 hf hiso hx u v w) hd
  simp only [at0] at this
  linarith

lemma Gauss {y : D} (hy : y ∈ S) (u v x w : D) :
    inner ℝ (Bf f y u v) (Bf f y x w) = inner ℝ (Bf f y x v) (Bf f y u w) := by
  have h1 := F6 hf hiso hy x u v w
  have h2 := F6 hf hiso hy u x v w
  rw [Csym12 hf hy x u v] at h1
  linarith

lemma G1 {y : D} (hy : y ∈ S) (z u v x w : D) :
    inner ℝ (Bf f y u v) (Cf f y z x w) + inner ℝ (Cf f y z u v) (Bf f y x w)
      = inner ℝ (Bf f y x v) (Cf f y z u w) + inner ℝ (Cf f y z x v) (Bf f y u w) := by
  have h0 : y + (0:ℝ) • z ∈ S := by simpa using hy
  have hd := ((dB hf h0 u v).inner ℝ (dB hf h0 x w)).sub ((dB hf h0 x v).inner ℝ (dB hf h0 u w))
  have := vanish hy z
    (g := fun y' => inner ℝ (Bf f y' u v) (Bf f y' x w) - inner ℝ (Bf f y' x v) (Bf f y' u w))
    (fun y' hy' => by simp [Gauss hf hiso hy' u v x w]) hd
  simp only [at0] at this
  linarith

lemma G2 {y : D} (hy : y ∈ S) (z u v x w : D) :
    inner ℝ (Bf f y u v) (Ef f y z z x w) + 2 * inner ℝ (Cf f y z u v) (Cf f y z x w)
      + inner ℝ (Ef f y z z u v) (Bf f y x w)
      = inner ℝ (Bf f y x v) (Ef f y z z u w) + 2 * inner ℝ (Cf f y z x v) (Cf f y z u w)
      + inner ℝ (Ef f y z z x v) (Bf f y u w) := by
  have h0 : y + (0:ℝ) • z ∈ S := by simpa using hy
  have hd := ((((dB hf h0 u v).inner ℝ (dC hf h0 z x w)).add
    ((dC hf h0 z u v).inner ℝ (dB hf h0 x w))).sub
    (((dB hf h0 x v).inner ℝ (dC hf h0 z u w)).add
    ((dC hf h0 z x v).inner ℝ (dB hf h0 u w))))
  have := vanish hy z
    (g := fun y' => (inner ℝ (Bf f y' u v) (Cf f y' z x w) + inner ℝ (Cf f y' z u v) (Bf f y' x w))
      - (inner ℝ (Bf f y' x v) (Cf f y' z u w) + inner ℝ (Cf f y' z x v) (Bf f y' u w)))
    (fun y' hy' => by simp [G1 hf hiso hy' z u v x w]) hd
  simp only [at0] at this
  have c1 := real_inner_comm (Cf f y z x w) (Cf f y z u v)
  have c2 := real_inner_comm (Cf f y z u w) (Cf f y z x v)
  linarith

omit hf in
lemma L0 {y : D} (hy : y ∈ S) (u v : K) (hu : ∀ w, inner ℝ u (f y w) = 0)
    (hv : ∀ w, inner ℝ v (f y w) = 0) (huv : inner ℝ u v = 0) (hv0 : v ≠ 0) : u = 0 := by
  by_contra hu0
  let b : Option (Option (Fin 4)) → K := fun o => match o with
    | none => u
    | some none => v
    | some (some i) => f y (EuclideanSpace.single i 1)
  have hsingle : ∀ i j : Fin 4, inner ℝ (f y (EuclideanSpace.single i 1))
      (f y (EuclideanSpace.single j 1)) = if i = j then 1 else 0 := by
    intro i j
    rw [F0 hiso hy, EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hli : LinearIndependent ℝ b := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro o
      rcases o with _ | _ | i
      · exact hu0
      · exact hv0
      · intro h0
        have := hsingle i i
        simp only [b] at h0
        rw [h0] at this
        simp at this
    · intro o1 o2 hne
      rcases o1 with _ | _ | i <;> rcases o2 with _ | _ | j
      · exact absurd rfl hne
      · exact huv
      · exact hu _
      · rw [real_inner_comm]; exact huv
      · exact absurd rfl hne
      · exact hv _
      · simp only [b]; rw [real_inner_comm]; exact hu _
      · simp only [b]; rw [real_inner_comm]; exact hv _
      · have hij : i ≠ j := fun h => hne (by rw [h])
        simp only [b]; rw [hsingle i j]; simp [hij]
  have := hli.fintype_card_le_finrank
  simp [finrank_euclideanSpace] at this

omit hf hiso in
lemma ext_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : D →L[ℝ] X)
    (h : ∀ i : Fin 4, L (EuclideanSpace.single i 1) = 0) (v : D) : L v = 0 := by
  have hv := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v
  rw [← hv]
  simp [map_sum, h]

lemma null_of {p : D} (hp : p ∈ S) (a e : D) (hn : Bf f p a a ≠ 0)
    (he : inner ℝ (Bf f p e a) (Bf f p a a) = 0) (v : D) : Bf f p e v = 0 := by
  have hea : Bf f p e a = 0 :=
    L0 hiso hp _ _ (fun w => F5 hf hiso hp e a w) (fun w => F5 hf hiso hp a a w) he hn
  apply L0 hiso hp _ _ (fun w => F5 hf hiso hp e v w) (fun w => F5 hf hiso hp a a w) _ hn
  rw [Gauss hf hiso hp e v a a, hea]; simp

lemma C_zero {p : D} (hp : p ∈ S) (a e : D) (hn : Bf f p a a ≠ 0)
    (hnull : ∀ v, Bf f p e v = 0) (z : D) : Cf f p z e e = 0 := by
  apply L0 hiso hp _ _ _ (fun w => F5 hf hiso hp a a w) _ hn
  · intro w
    have := F6 hf hiso hp z e e w
    rw [hnull e] at this; simpa using this
  · have := G1 hf hiso hp z e e a a
    rw [hnull e, F2 hf hiso hp a e, hnull a] at this
    simpa using this

lemma E_pos {p : D} (hp : p ∈ S) (a e : D) (hn : Bf f p a a ≠ 0)
    (hnull : ∀ v, Bf f p e v = 0) (i : D) :
    0 ≤ inner ℝ (Bf f p i i) (Ef f p e e i i) := by
  have h := G2 hf hiso hp i i i e e
  have hC := C_zero hf hiso hp a e hn hnull i
  rw [hnull e, hC, hnull i, F2 hf hiso hp i e, hnull i, Csym23 hf hiso hp i i e] at h
  have hE : Ef f p e e i i = Ef f p i i e e := by
    rw [Esym23 hf hp e e i i, Esym12 hf hp e i e i, Esym34 hf hiso hp i e e i,
      Esym23 hf hp i e i e]
  rw [hE]
  simp at h
  rw [h]
  positivity

lemma B_self {z : D} (hz : z ∈ S) : Bf f z z = 0 := by
  ext1 w
  rw [F2 hf hiso hz z w, F1 hiso hz w]; rfl

lemma hom {y : D} (hy : y ∈ S) {r : ℝ} (hr : 0 < r) : f (r • y) = f y := by
  have hy0 : y ≠ 0 := hy
  have hmem : ∀ s : ℝ, 0 < s → s • y ∈ S := fun s hs =>
    (show s • y ≠ 0 from smul_ne_zero hs.ne' hy0)
  have hder : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ => f (s • y)) 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => s • y) y s := by
      simpa using (hasDerivAt_id s).smul_const y
    have h2 := (hf0 hf (hmem s hs)).comp_hasDerivAt s h1
    have h3 : Bf f (s • y) y = 0 := by
      have hb := B_self hf hiso (hmem s hs)
      rw [map_smul] at hb
      exact (smul_eq_zero.mp hb).resolve_left hs.ne'
    simp only [Bf] at h3
    rw [h3] at h2
    exact h2
  have := isOpen_Ioi.is_const_of_deriv_eq_zero (𝕜 := ℝ) isPreconnected_Ioi
    (f := fun s : ℝ => f (s • y))
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hder s hs).deriv) (x := r) (y := 1) hr (Set.mem_Ioi.mpr one_pos)
  simpa using this

lemma Bscale {y : D} (hy : y ∈ S) {r : ℝ} (hr : 0 < r) : Bf f (r • y) = r⁻¹ • Bf f y := by
  have hev : (fun x => f (r • x)) =ᶠ[𝓝 y] f := by
    filter_upwards [S_open.mem_nhds hy] with x hx
    exact hom hf hiso hx hr
  have h1 := fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := y) r
  rw [hev.fderiv_eq] at h1
  simp only [Bf]
  rw [h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

omit hf hiso in
lemma no_max {g g1 : ℝ → ℝ} {c : ℝ} (hmax : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (g1 t) t) (hd1 : HasDerivAt g1 c 0) (hc : 0 < c) :
    False := by
  have hg10 : g1 0 = 0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  have hev : deriv g =ᶠ[𝓝 0] g1 := by
    filter_upwards [hd] with t ht; exact ht.deriv
  have h2 : deriv (deriv g) 0 = c := by rw [hev.deriv_eq]; exact hd1.deriv
  have h1 : deriv g 0 = 0 := by rw [hev.eq_of_nhds]; exact hg10
  have hmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [h2]; exact hc) h1
      hd.self_of_nhds.differentiableAt.continuousAt
  have hconst : (fun t => g t - g 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hmax, hmin] with t h1 h2
    show g t - g 0 = 0
    linarith
  have hd' : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun t => g t - g 0) (g1 t) t := by
    filter_upwards [hd] with t ht; exact ht.sub_const _
  have := deriv_ev_zero hconst hd'
  have hc0 := deriv_zero_of_ev this hd1
  linarith

noncomputable def Qf (f : D → (D →L[ℝ] K)) (y : D) : ℝ :=
  ∑ i : Fin 4, ‖Bf f y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ^ 2

noncomputable def Gf (f : D → (D →L[ℝ] K)) (y : D) : ℝ := ‖y‖ ^ 2 * Qf f y

lemma Gscale {y : D} (hy : y ∈ S) {r : ℝ} (hr : 0 < r) : Gf f (r • y) = Gf f y := by
  unfold Gf Qf
  rw [Bscale hf hiso hy hr]
  simp only [smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [Real.norm_eq_abs, abs_of_pos hr, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  field_simp

omit hiso in
lemma Gcont : ContinuousOn (Gf f) S := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  have hB : ContinuousAt (Bf f) y := (hf1 hf hy).continuousAt
  unfold Gf Qf
  apply ContinuousAt.mul (by fun_prop)
  have hT : ∀ i : Fin 4, ContinuousAt (fun y => ‖Bf f y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)‖ ^ 2) y := fun i =>
    ((hB.clm_apply continuousAt_const).clm_apply continuousAt_const).norm.pow 2
  simp only [Fin.sum_univ_four]
  exact (((hT 0).add (hT 1)).add (hT 2)).add (hT 3)

omit hf hiso in
lemma Gnonneg (y : D) : 0 ≤ Gf f y := by
  unfold Gf Qf; positivity


lemma Bzero {y : D} (hy : y ∈ S)
    (h : ∀ i : Fin 4, Bf f y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0) :
    Bf f y = 0 := by
  have hij : ∀ i j : Fin 4, Bf f y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
    intro i j
    have := Gauss hf hiso hy (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    rw [F2 hf hiso hy (EuclideanSpace.single j 1) (EuclideanSpace.single i 1), h i, h j,
      inner_zero_left, inner_self_eq_zero] at this
    exact this
  have h1 : ∀ i (v : D), Bf f y (EuclideanSpace.single i 1) v = 0 := fun i v =>
    ext_basis (Bf f y (EuclideanSpace.single i 1)) (fun j => hij i j) v
  ext1 u
  have := ext_basis (Bf f y) (fun i => ContinuousLinearMap.ext (h1 i)) u
  rw [this]; rfl

lemma key {p : D} (hp : p ∈ S) (hmax : ∀ y ∈ S, Gf f y ≤ Gf f p) (hQ : 0 < Qf f p) : False := by
  obtain ⟨i0, hi0⟩ : ∃ i : Fin 4,
      Bf f p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    unfold Qf at hQ
    simp [hc] at hQ
  set a : D := EuclideanSpace.single i0 1
  let Φ : D →L[ℝ] ℝ × ℝ :=
    ((innerSL ℝ (Bf f p a a)).comp ((Bf f p).flip a)).prod (innerSL ℝ p)
  have hker : LinearMap.ker (Φ : D →ₗ[ℝ] ℝ × ℝ) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [finrank_euclideanSpace])
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Φ,
    ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.flip_apply] at he
  obtain ⟨he1, hpe⟩ := he
  rw [real_inner_comm] at he1
  have hnull := null_of hf hiso hp a e hi0 he1
  set b : Fin 4 → D := fun i => EuclideanSpace.single i 1 with hb
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p + s • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  let g : ℝ → ℝ := fun t => inner ℝ (p + t • e) (p + t • e) *
    ∑ i, inner ℝ (Bf f (p + t • e) (b i) (b i)) (Bf f (p + t • e) (b i) (b i))
  let g1 : ℝ → ℝ := fun t => (inner ℝ (p + t • e) e + inner ℝ e (p + t • e)) *
    ∑ i, inner ℝ (Bf f (p + t • e) (b i) (b i)) (Bf f (p + t • e) (b i) (b i)) +
    inner ℝ (p + t • e) (p + t • e) *
      ∑ i, (inner ℝ (Bf f (p + t • e) (b i) (b i)) (Cf f (p + t • e) e (b i) (b i)) +
      inner ℝ (Cf f (p + t • e) e (b i) (b i)) (Bf f (p + t • e) (b i) (b i)))
  have hgG : ∀ t : ℝ, g t = Gf f (p + t • e) := fun t => by
    simp only [g, Gf, Qf, real_inner_self_eq_norm_sq, b]
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (g1 t) t := by
    filter_upwards [line_ev hp e 0 (by simpa using hp)] with t ht
    exact ((hγ t).inner ℝ (hγ t)).mul (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (dB hf ht (b i) (b i)).inner ℝ (dB hf ht (b i) (b i)))
  have hmaxg : IsLocalMax g 0 := by
    filter_upwards [line_ev hp e 0 (by simpa using hp)] with t ht
    rw [hgG, hgG]
    simpa using hmax _ ht
  have h0 : p + (0:ℝ) • e ∈ S := by simpa using hp
  have hγe : ∀ t : ℝ, HasDerivAt (fun s : ℝ => inner ℝ (p + s • e) e + inner ℝ e (p + s • e))
      (inner ℝ e e + inner ℝ e e) t := fun t => by
    have := ((hγ t).inner ℝ (hasDerivAt_const t e)).add
      ((hasDerivAt_const t e).inner ℝ (hγ t))
    simp only [inner_zero_right, inner_zero_left, zero_add, add_zero] at this
    exact this
  have hd1 := ((hγe 0).mul (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (dB hf h0 (b i) (b i)).inner ℝ (dB hf h0 (b i) (b i)))).add
    (((hγ 0).inner ℝ (hγ 0)).mul (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((dB hf h0 (b i) (b i)).inner ℝ (dC hf h0 e (b i) (b i))).add
      ((dC hf h0 e (b i) (b i)).inner ℝ (dB hf h0 (b i) (b i)))))
  refine no_max hmaxg hd hd1 ?_
  have hQ' : 0 < ∑ i, inner ℝ (Bf f p (b i) (b i)) (Bf f p (b i) (b i)) := by
    simpa [Qf, real_inner_self_eq_norm_sq, b] using hQ
  have he' : 0 < inner ℝ e e := real_inner_self_pos.mpr he0
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ inner ℝ (Bf f p (b i) (b i)) (Ef f p e e (b i) (b i)) +
      inner ℝ (Cf f p e (b i) (b i)) (Cf f p e (b i) (b i)) +
      (inner ℝ (Cf f p e (b i) (b i)) (Cf f p e (b i) (b i)) +
      inner ℝ (Ef f p e e (b i) (b i)) (Bf f p (b i) (b i))) := by
    intro i _
    have h1 := E_pos hf hiso hp a e hi0 hnull (b i)
    have h2 := real_inner_self_nonneg (x := Cf f p e (b i) (b i))
    have h3 := real_inner_comm (Ef f p e e (b i) (b i)) (Bf f p (b i) (b i))
    linarith
  have hS := Finset.sum_nonneg hterm
  have hpp : 0 ≤ inner ℝ p p := real_inner_self_nonneg
  have hpe' : inner ℝ e p = 0 := by rw [real_inner_comm]; exact hpe
  simp only [at0, hpe', hpe, Pi.add_apply, add_zero, zero_add, zero_mul]
  nlinarith [mul_nonneg hpp hS, mul_pos (add_pos he' he') hQ']

end OMA.S_mo_364499.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364499.main) := by
  open OMA.S_mo_364499 OMA.S_mo_364499.Aux in
  rintro ⟨f, ⟨x, hx, y, hy, hne⟩, hf, hiso⟩
  -- some point with nonzero derivative
  have hex : ∃ z ∈ puncturedDomain, Bf f z ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    have hconn : IsConnected puncturedDomain :=
      isConnected_compl_singleton_of_one_lt_rank (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num) 0
    exact S_open.is_const_of_fderiv_eq_zero hconn.isPreconnected
      (fun z hz => ((cd0 hf hz).differentiableAt (by simp)).differentiableWithinAt)
      (fun z hz => hc z hz) hx hy
  obtain ⟨z, hz, hBz⟩ := hex
  have hsph : Metric.sphere (0:Domain) 1 ⊆ puncturedDomain := by
    intro w hw
    show w ≠ 0
    intro h0; rw [h0] at hw; simp at hw
  obtain ⟨p, hp, hpmax⟩ := (isCompact_sphere (0:Domain) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) ((Gcont hf).mono hsph)
  have hmax : ∀ w ∈ puncturedDomain, Gf f w ≤ Gf f p := by
    intro w hw
    have hw0 : w ≠ 0 := hw
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hu : ‖w‖⁻¹ • w ∈ Metric.sphere (0:Domain) 1 := by
      simp [norm_smul, hn.ne']
    have := Gscale hf hiso (hsph hu) hn
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at this
    rw [this]
    exact hpmax hu
  have hQ : 0 < Qf f p := by
    have hGz : 0 < Gf f z := by
      rcases (Gnonneg (f := f) z).lt_or_eq with h | h
      · exact h
      · exfalso; apply hBz
        apply Bzero hf hiso hz
        intro i
        have hz0 : z ≠ 0 := hz
        have hQz : Qf f z = 0 := by
          unfold Gf at h
          rcases mul_eq_zero.mp h.symm with h1 | h1
          · simp at h1; exact absurd h1 hz0
          · exact h1
        unfold Qf at hQz
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hQz i
          (Finset.mem_univ _)
        simpa using this
    have hGp := lt_of_lt_of_le hGz (hmax z hz)
    unfold Gf at hGp
    have hp1 : ‖p‖ = 1 := by simpa using hp
    rw [hp1] at hGp
    simpa using hGp
  exact key hf hiso (hsph hp) hmax hQ
