import OMAStatements.S_mo_172613

namespace OMA.Mo172613Proof

open scoped BigOperators
open OMA.S_mo_172613

section GradedLocalization

variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
variable (G : ℤ × ℤ → Submodule A T) [GradedAlgebra G]

private noncomputable def comp (d : ℤ × ℤ) : T →ₗ[A] T :=
  (DirectSum.toModule A (ℤ × ℤ) T fun idx =>
    if idx = d then (G idx).subtype else 0).comp
    (DirectSum.decomposeLinearEquiv G).toLinearMap

private lemma comp_of_mem {idx d : ℤ × ℤ} {u : T} (hu : u ∈ G idx) :
    comp G d u = if idx = d then u else 0 := by
  change (DirectSum.toModule A (ℤ × ℤ) T fun i => if i = d then (G i).subtype else 0)
      (DirectSum.decompose G u) = _
  rw [DirectSum.decompose_of_mem G hu]
  have h := DirectSum.toModule_lof A (M := fun i => ↥(G i))
    (φ := fun i => if i = d then (G i).subtype else 0) idx ⟨u, hu⟩
  change (DirectSum.toModule A (ℤ × ℤ) T fun i => if i = d then (G i).subtype else 0)
      (DirectSum.of (fun i => ↥(G i)) idx ⟨u, hu⟩) = _
  rw [show DirectSum.of (fun i => ↥(G i)) idx ⟨u, hu⟩ =
      DirectSum.lof A (ℤ × ℤ) (fun i => ↥(G i)) idx ⟨u, hu⟩ from rfl, h]
  split_ifs <;> rfl

private lemma comp_mem (d : ℤ × ℤ) (u : T) : comp G d u ∈ G d := by
  refine DirectSum.Decomposition.inductionOn G ?_ ?_ ?_ u
  · simp
  · intro idx m
    rw [comp_of_mem G m.2]
    split_ifs with h
    · subst h; exact m.2
    · exact Submodule.zero_mem _
  · intro m₁ m₂ h₁ h₂
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂

private lemma eq_of_mem_of_ne_zero {b₁ b₂ : ℤ × ℤ} {y : T}
    (h₁ : y ∈ G b₁) (h₂ : y ∈ G b₂) (hy : y ≠ 0) : b₁ = b₂ := by
  by_contra hne
  have h1 : comp G b₁ y = y := by rw [comp_of_mem G h₁, if_pos rfl]
  have h2 : comp G b₁ y = 0 := by rw [comp_of_mem G h₂, if_neg (Ne.symm hne)]
  exact hy (h1.symm.trans h2)

private lemma comp_mul_of_mem {d b : ℤ × ℤ} {m : T} (hm : m ∈ G b) (u : T) :
    comp G (d + b) (m * u) = m * comp G d u := by
  refine DirectSum.Decomposition.inductionOn G ?_ ?_ ?_ u
  · simp
  · intro idx y
    have hmy : m * (y : T) ∈ G (b + idx) := SetLike.mul_mem_graded hm y.2
    rw [comp_of_mem G hmy, comp_of_mem G y.2]
    have hiff : b + idx = d + b ↔ idx = d := by
      rw [add_comm b idx, add_right_cancel_iff]
    by_cases h : idx = d
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  · intro u₁ u₂ h₁ h₂
    rw [mul_add, map_add, h₁, h₂, map_add, mul_add]

private lemma exists_finset_sum_comp (u : T) :
    ∃ S : Finset (ℤ × ℤ), ∀ F : Finset (ℤ × ℤ), S ⊆ F → ∑ p ∈ F, comp G p u = u := by
  refine DirectSum.Decomposition.inductionOn G ?_ ?_ ?_ u
  · exact ⟨∅, fun F _ => by simp⟩
  · intro idx y
    refine ⟨{idx}, fun F hF => ?_⟩
    have hmem : idx ∈ F := hF (Finset.mem_singleton_self idx)
    calc ∑ p ∈ F, comp G p (y : T)
        = ∑ p ∈ F, (if idx = p then (y : T) else 0) :=
          Finset.sum_congr rfl fun p _ => comp_of_mem G y.2
      _ = (y : T) := by simp [hmem]
  · rintro u₁ u₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    refine ⟨S₁ ∪ S₂, fun F hF => ?_⟩
    simp_rw [map_add]
    rw [Finset.sum_add_distrib, h₁ F (Finset.union_subset_left hF),
      h₂ F (Finset.union_subset_right hF)]

private lemma transverse_add (vertical : Bool) (a b : ℤ × ℤ) :
    transverse vertical (a + b) = transverse vertical a + transverse vertical b := by
  cases vertical <;> simp [transverse]

private lemma transverse_sub (vertical : Bool) (a b : ℤ × ℤ) :
    transverse vertical (a - b) = transverse vertical a - transverse vertical b := by
  cases vertical <;> simp [transverse]

private lemma transverse_zero (vertical : Bool) :
    transverse vertical (0 : ℤ × ℤ) = 0 := by
  cases vertical <;> simp [transverse]

private lemma eq_of_transverse_eq (vertical : Bool) {a b : ℤ × ℤ}
    (h1 : transverse vertical a = transverse vertical b)
    (h2 : transverse (!vertical) a = transverse (!vertical) b) : a = b := by
  cases vertical <;> simp [transverse] at h1 h2 <;> ext <;> assumption

private noncomputable def transSum (vertical : Bool) (t₀ : ℤ) : T →ₗ[A] T :=
  (DirectSum.toModule A (ℤ × ℤ) T fun idx =>
    if transverse vertical idx = t₀ then (G idx).subtype else 0).comp
    (DirectSum.decomposeLinearEquiv G).toLinearMap

private lemma transSum_of_mem (vertical : Bool) (t₀ : ℤ) {idx : ℤ × ℤ} {u : T}
    (hu : u ∈ G idx) :
    transSum G vertical t₀ u = if transverse vertical idx = t₀ then u else 0 := by
  change (DirectSum.toModule A (ℤ × ℤ) T fun i =>
      if transverse vertical i = t₀ then (G i).subtype else 0)
      (DirectSum.decompose G u) = _
  rw [DirectSum.decompose_of_mem G hu]
  have h := DirectSum.toModule_lof A (M := fun i => ↥(G i))
    (φ := fun i => if transverse vertical i = t₀ then (G i).subtype else 0) idx ⟨u, hu⟩
  change (DirectSum.toModule A (ℤ × ℤ) T fun i =>
      if transverse vertical i = t₀ then (G i).subtype else 0)
      (DirectSum.of (fun i => ↥(G i)) idx ⟨u, hu⟩) = _
  rw [show DirectSum.of (fun i => ↥(G i)) idx ⟨u, hu⟩ =
      DirectSum.lof A (ℤ × ℤ) (fun i => ↥(G i)) idx ⟨u, hu⟩ from rfl, h]
  split_ifs <;> rfl

private lemma transSum_mul_of_mem (vertical : Bool) (t₀ : ℤ) {b : ℤ × ℤ} {m : T}
    (hm : m ∈ G b) (hb : transverse vertical b = 0) (u : T) :
    transSum G vertical t₀ (m * u) = m * transSum G vertical t₀ u := by
  refine DirectSum.Decomposition.inductionOn G ?_ ?_ ?_ u
  · simp
  · intro idx y
    have hmy : m * (y : T) ∈ G (b + idx) := SetLike.mul_mem_graded hm y.2
    rw [transSum_of_mem G vertical t₀ hmy, transSum_of_mem G vertical t₀ y.2]
    rw [transverse_add, hb, zero_add]
    split_ifs <;> simp
  · intro u₁ u₂ h₁ h₂
    rw [mul_add, map_add, h₁, h₂, map_add, mul_add]

private lemma cechDenoms_homogeneous (vertical : Bool) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) {m : T} (hm : m ∈ cechDenoms x s) :
    ∃ b : ℤ × ℤ, transverse vertical b = 0 ∧ m ∈ G b := by
  refine Submonoid.closure_induction ?_ ?_ ?_ hm
  · rintro _ ⟨j, _, rfl⟩
    exact hx j
  · exact ⟨(0, 0), transverse_zero vertical, SetLike.one_mem_graded G⟩
  · rintro m₁ m₂ _ _ ⟨b₁, hb₁, hm₁⟩ ⟨b₂, hb₂, hm₂⟩
    exact ⟨b₁ + b₂, by rw [transverse_add, hb₁, hb₂, add_zero],
      SetLike.mul_mem_graded hm₁ hm₂⟩

private lemma loc_mk_eq_zero_of_denom_zero {S : Submonoid T} (u : T) (v : S)
    (hv : (v : T) = 0) : Localization.mk u v = 0 := by
  rw [← Localization.mk_zero (S := S) 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨v, by simp [hv]⟩

private lemma loc_eq_zero_of_zero_mem {S : Submonoid T} (h0 : (0 : T) ∈ S)
    (z : Localization S) : z = 0 := by
  refine Localization.ind ?_ z
  rintro ⟨u, v⟩
  rw [← Localization.mk_zero (S := S) 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨⟨0, h0⟩, by simp⟩

private noncomputable def locTransProj (vertical : Bool) (t₀ : ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (z : Localization (cechDenoms x s)) :
    Localization (cechDenoms x s) :=
  Localization.liftOn z (fun u v => Localization.mk (transSum G vertical t₀ u) v) (by
    intro u₁ u₂ v₁ v₂ hr
    rw [Localization.r_iff_exists] at hr
    rcases hr with ⟨w, hw⟩
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨w, ?_⟩
    rcases cechDenoms_homogeneous G vertical x hx s w.2 with ⟨bw, hbw, hmw⟩
    rcases cechDenoms_homogeneous G vertical x hx s v₁.2 with ⟨b₁, hb₁, hm₁⟩
    rcases cechDenoms_homogeneous G vertical x hx s v₂.2 with ⟨b₂, hb₂, hm₂⟩
    have hweq : (w : T) * ((v₂ : T) * u₁) = (w : T) * ((v₁ : T) * u₂) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hw
    have h1 := congrArg (transSum G vertical t₀) hweq
    rw [transSum_mul_of_mem G vertical t₀ hmw hbw,
      transSum_mul_of_mem G vertical t₀ hm₂ hb₂,
      transSum_mul_of_mem G vertical t₀ hmw hbw,
      transSum_mul_of_mem G vertical t₀ hm₁ hb₁] at h1
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h1)

private lemma locTransProj_mk (vertical : Bool) (t₀ : ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (u : T) (v : cechDenoms x s) :
    locTransProj G vertical t₀ x hx s (Localization.mk u v) =
      Localization.mk (transSum G vertical t₀ u) v := rfl

private lemma locTransProj_add (vertical : Bool) (t₀ : ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (z₁ z₂ : Localization (cechDenoms x s)) :
    locTransProj G vertical t₀ x hx s (z₁ + z₂) =
      locTransProj G vertical t₀ x hx s z₁ + locTransProj G vertical t₀ x hx s z₂ := by
  refine Localization.ind (fun ⟨u₁, v₁⟩ => Localization.ind (fun ⟨u₂, v₂⟩ => ?_) z₂) z₁
  rw [Localization.add_mk, locTransProj_mk, locTransProj_mk, locTransProj_mk,
    Localization.add_mk]
  rcases cechDenoms_homogeneous G vertical x hx s v₁.2 with ⟨b₁, hb₁, hm₁⟩
  rcases cechDenoms_homogeneous G vertical x hx s v₂.2 with ⟨b₂, hb₂, hm₂⟩
  rw [map_add, transSum_mul_of_mem G vertical t₀ hm₁ hb₁,
    transSum_mul_of_mem G vertical t₀ hm₂ hb₂]

private lemma locTransProj_zero (vertical : Bool) (t₀ : ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) :
    locTransProj G vertical t₀ x hx s 0 = 0 := by
  rw [← Localization.mk_zero (S := cechDenoms x s) 1, locTransProj_mk, map_zero,
    Localization.mk_zero]

private lemma locTransProj_smul (vertical : Bool) (t₀ : ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (r : A) (z : Localization (cechDenoms x s)) :
    locTransProj G vertical t₀ x hx s ((algebraMap A T r) • z) =
      (algebraMap A T r) • locTransProj G vertical t₀ x hx s z := by
  refine Localization.ind (fun ⟨u, v⟩ => ?_) z
  rw [Localization.smul_mk, locTransProj_mk, locTransProj_mk, Localization.smul_mk]
  change Localization.mk (transSum G vertical t₀ (algebraMap A T r * u)) v =
    Localization.mk (algebraMap A T r * transSum G vertical t₀ u) v
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

private lemma locTransProj_cechRestriction (vertical : Bool) (t₀ : ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    {s t : Finset (Fin n)} (h : s ⊆ t) (z : Localization (cechDenoms x s)) :
    locTransProj G vertical t₀ x hx t (cechRestriction x s t h z) =
      cechRestriction x s t h (locTransProj G vertical t₀ x hx s z) := by
  refine Localization.ind (fun ⟨u, v⟩ => ?_) z
  have hsub : cechDenoms x s ≤ Submonoid.comap (RingHom.id T) (cechDenoms x t) := by
    change cechDenoms x s ≤ cechDenoms x t
    unfold cechDenoms
    apply Submonoid.closure_mono
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, h hj, rfl⟩
  have hmap : ∀ a : T, cechRestriction x s t h (Localization.mk a v) =
      Localization.mk a (⟨(v : T), hsub v.2⟩ : cechDenoms x t) := by
    intro a
    change IsLocalization.map (Localization (cechDenoms x t)) (RingHom.id T) hsub
      (Localization.mk a v) = _
    rw [Localization.mk_eq_mk',
      IsLocalization.map_mk' (M := cechDenoms x s) (S := Localization (cechDenoms x s))
        (T := cechDenoms x t) (Q := Localization (cechDenoms x t)) hsub a v,
      ← Localization.mk_eq_mk']
    rfl
  rw [hmap, locTransProj_mk, locTransProj_mk, hmap]

private noncomputable def cechDenomDeg (vertical : Bool) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (v : cechDenoms x s) : ℤ × ℤ :=
  Classical.choose (cechDenoms_homogeneous G vertical x hx s v.2)

private lemma cechDenomDeg_mem (vertical : Bool) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (v : cechDenoms x s) :
    (v : T) ∈ G (cechDenomDeg G vertical x hx s v) :=
  (Classical.choose_spec (cechDenoms_homogeneous G vertical x hx s v.2)).2

private lemma cechDenomDeg_eq_of_mem (vertical : Bool) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (h0 : (0 : T) ∉ cechDenoms x s)
    (v : cechDenoms x s) {b : ℤ × ℤ} (hb : (v : T) ∈ G b) :
    b = cechDenomDeg G vertical x hx s v := by
  have hv : (v : T) ≠ 0 := fun h => h0 (h ▸ v.2)
  exact eq_of_mem_of_ne_zero G hb (cechDenomDeg_mem G vertical x hx s v) hv

private lemma cechDenomDeg_mul (vertical : Bool) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (h0 : (0 : T) ∉ cechDenoms x s)
    (v₁ v₂ : cechDenoms x s) :
    cechDenomDeg G vertical x hx s (v₁ * v₂) =
      cechDenomDeg G vertical x hx s v₁ + cechDenomDeg G vertical x hx s v₂ := by
  symm
  exact cechDenomDeg_eq_of_mem G vertical x hx s h0 (v₁ * v₂)
    (SetLike.mul_mem_graded (cechDenomDeg_mem G vertical x hx s v₁)
      (cechDenomDeg_mem G vertical x hx s v₂))

private noncomputable def locBiProjAux (vertical : Bool) (a₀ : ℤ × ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (z : Localization (cechDenoms x s)) :
    Localization (cechDenoms x s) :=
  Localization.liftOn z
    (fun u v => Localization.mk (comp G (a₀ + cechDenomDeg G vertical x hx s v) u) v) (by
    intro u₁ u₂ v₁ v₂ hr
    rw [Localization.r_iff_exists] at hr
    rcases hr with ⟨w, hw⟩
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨w, ?_⟩
    set dw := cechDenomDeg G vertical x hx s w
    set d₁ := cechDenomDeg G vertical x hx s v₁
    set d₂ := cechDenomDeg G vertical x hx s v₂
    have hmw : (w : T) ∈ G dw := cechDenomDeg_mem G vertical x hx s w
    have hm₁ : (v₁ : T) ∈ G d₁ := cechDenomDeg_mem G vertical x hx s v₁
    have hm₂ : (v₂ : T) ∈ G d₂ := cechDenomDeg_mem G vertical x hx s v₂
    have hmwd₂ : (w : T) * (v₂ : T) ∈ G (dw + d₂) := SetLike.mul_mem_graded hmw hm₂
    have hmwd₁ : (w : T) * (v₁ : T) ∈ G (dw + d₁) := SetLike.mul_mem_graded hmw hm₁
    have hweq : ((w : T) * (v₂ : T)) * u₁ = ((w : T) * (v₁ : T)) * u₂ := by
      have : (w : T) * ((v₂ : T) * u₁) = (w : T) * ((v₁ : T) * u₂) := by
        simpa only [mul_comm, mul_left_comm, mul_assoc] using hw
      simpa only [mul_assoc] using this
    have hdeg : (a₀ + d₁) + (dw + d₂) = (a₀ + d₂) + (dw + d₁) := by abel
    have hc := congrArg (comp G ((a₀ + d₁) + (dw + d₂))) hweq
    rw [comp_mul_of_mem G hmwd₂ u₁, hdeg, comp_mul_of_mem G hmwd₁ u₂] at hc
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hc)

private lemma locBiProjAux_mk (vertical : Bool) (a₀ : ℤ × ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (u : T) (v : cechDenoms x s) :
    locBiProjAux G vertical a₀ x hx s (Localization.mk u v) =
      Localization.mk (comp G (a₀ + cechDenomDeg G vertical x hx s v) u) v := rfl

private noncomputable def locBiProj (vertical : Bool) (a₀ : ℤ × ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (z : Localization (cechDenoms x s)) :
    Localization (cechDenoms x s) :=
  by
    classical
    exact if (0 : T) ∈ cechDenoms x s then 0
      else locBiProjAux G vertical a₀ x hx s z

private lemma locBiProj_add (vertical : Bool) (a₀ : ℤ × ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (z₁ z₂ : Localization (cechDenoms x s)) :
    locBiProj G vertical a₀ x hx s (z₁ + z₂) =
      locBiProj G vertical a₀ x hx s z₁ + locBiProj G vertical a₀ x hx s z₂ := by
  classical
  unfold locBiProj
  split_ifs with h0
  · simp
  · refine Localization.ind (fun ⟨u₁, v₁⟩ => Localization.ind (fun ⟨u₂, v₂⟩ => ?_) z₂) z₁
    rw [Localization.add_mk, locBiProjAux_mk, locBiProjAux_mk, locBiProjAux_mk,
      Localization.add_mk, cechDenomDeg_mul G vertical x hx s h0 v₁ v₂, map_add]
    have h1 : a₀ + (cechDenomDeg G vertical x hx s v₁ + cechDenomDeg G vertical x hx s v₂) =
        (a₀ + cechDenomDeg G vertical x hx s v₂) + cechDenomDeg G vertical x hx s v₁ := by abel
    have h2 : a₀ + (cechDenomDeg G vertical x hx s v₁ + cechDenomDeg G vertical x hx s v₂) =
        (a₀ + cechDenomDeg G vertical x hx s v₁) + cechDenomDeg G vertical x hx s v₂ := by abel
    rw [h1, comp_mul_of_mem G (cechDenomDeg_mem G vertical x hx s v₁) u₂,
      ← h1, h2, comp_mul_of_mem G (cechDenomDeg_mem G vertical x hx s v₂) u₁]

private lemma locBiProj_zero (vertical : Bool) (a₀ : ℤ × ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) :
    locBiProj G vertical a₀ x hx s 0 = 0 := by
  classical
  unfold locBiProj
  split_ifs with h0
  · rfl
  · rw [← Localization.mk_zero (S := cechDenoms x s) 1, locBiProjAux_mk, map_zero,
      Localization.mk_zero]

private lemma locBiProj_smul (vertical : Bool) (a₀ : ℤ × ℤ) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (r : A) (z : Localization (cechDenoms x s)) :
    locBiProj G vertical a₀ x hx s ((algebraMap A T r) • z) =
      (algebraMap A T r) • locBiProj G vertical a₀ x hx s z := by
  classical
  unfold locBiProj
  split_ifs with h0
  · simp
  · refine Localization.ind (fun ⟨u, v⟩ => ?_) z
    rw [Localization.smul_mk, locBiProjAux_mk, locBiProjAux_mk, Localization.smul_mk]
    change Localization.mk (comp G (a₀ + cechDenomDeg G vertical x hx s v)
        (algebraMap A T r * u)) v =
      Localization.mk (algebraMap A T r * comp G (a₀ + cechDenomDeg G vertical x hx s v) u) v
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

private lemma exists_finset_sum_locBiProj (vertical : Bool) {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (s : Finset (Fin n)) (z : Localization (cechDenoms x s)) :
    ∃ S : Finset (ℤ × ℤ), ∀ F : Finset (ℤ × ℤ), S ⊆ F →
      ∑ a₀ ∈ F, locBiProj G vertical a₀ x hx s z = z := by
  classical
  by_cases h0 : (0 : T) ∈ cechDenoms x s
  · refine ⟨∅, fun F _ => ?_⟩
    have hz : z = 0 := loc_eq_zero_of_zero_mem h0 z
    simp [locBiProj, h0, hz]
  · refine Localization.ind (fun ⟨u, v⟩ => ?_) z
    rcases exists_finset_sum_comp G u with ⟨Su, hSu⟩
    set dv := cechDenomDeg G vertical x hx s v
    refine ⟨Su.image (fun p => p - dv), fun F hF => ?_⟩
    have hsum_mk : ∀ (G' : Finset (ℤ × ℤ)) (f : ℤ × ℤ → T),
        ∑ a₀ ∈ G', Localization.mk (f a₀) v = Localization.mk (∑ a₀ ∈ G', f a₀) v := by
      intro G' f
      induction G' using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        rw [Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul]
        ring
    have hloc : ∑ a₀ ∈ F, locBiProj G vertical a₀ x hx s (Localization.mk u v) =
        ∑ a₀ ∈ F, Localization.mk (comp G (a₀ + dv) u) v := by
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      simp only [locBiProj, h0, ↓reduceIte, locBiProjAux_mk, dv]
    rw [hloc, hsum_mk]
    congr 1
    have hsub : Su ⊆ F.image (fun a₀ => a₀ + dv) := by
      intro p hp
      have hp' : p - dv ∈ F := hF (Finset.mem_image_of_mem _ hp)
      exact Finset.mem_image.mpr ⟨p - dv, hp', sub_add_cancel p dv⟩
    have hinj : Set.InjOn (fun a₀ : ℤ × ℤ => a₀ + dv) (F : Set (ℤ × ℤ)) :=
      fun a₁ _ a₂ _ h => add_right_cancel h
    have himg : ∑ p ∈ F.image (fun a₀ => a₀ + dv), comp G p u =
        ∑ a₀ ∈ F, comp G (a₀ + dv) u :=
      Finset.sum_image hinj
    rw [← himg]
    exact hSu (F.image (fun a₀ => a₀ + dv)) hsub

private theorem axisComparison_of_generators
    (vertical : Bool)
    (hneg : ∀ p q : ℤ, p < 0 ∨ q < 0 → G (p, q) = ⊥)
    {n : ℕ} (x : Fin n → T)
    (hx : ∀ j, ∃ k : ℤ × ℤ, transverse vertical k = 0 ∧ x j ∈ G k)
    (i : ℕ) (k : ℤ × ℤ) :
    axisComparison G vertical x i k := by
  classical
  unfold axisComparison
  dsimp only
  let : Module A (CechSpace x) := Module.compHom (CechSpace x) (algebraMap A T)
  let d : CechSpace x →ₗ[A] CechSpace x :=
    { toFun := cechDifferential x
      map_add' := fun a b => (cechDifferential x).map_add a b
      map_smul' := fun a b => (cechDifferential x).map_smul (algebraMap A T a) b }
  let full (j : ℕ) : Submodule A (CechSpace x) :=
    Submodule.span A {c | ∃ (s : Finset (Fin n)) (v : Localization (cechDenoms x s)),
      s.card = j ∧ c = Pi.single s v}
  let piece (j : ℕ) (P : ℤ × ℤ → Prop) : Submodule A (CechSpace x) :=
    Submodule.span A {c | ∃ (s : Finset (Fin n)) (u : T) (v : cechDenoms x s)
        (a b : ℤ × ℤ),
      s.card = j ∧ u ∈ G (a + b) ∧ (v : T) ∈ G b ∧ P a ∧
        c = Pi.single s (Localization.mk u v)}
  let slice (j : ℕ) := piece j (fun a => transverse vertical a = transverse vertical k)
  let along (j : ℕ) := piece j (fun a => transverse (!vertical) a = transverse (!vertical) k)
  let Z := piece i (fun a => a = k) ⊓ d.ker
  let Zslice := (slice i ⊓ along i) ⊓ d.ker
  let B := if i = 0 then ⊥ else (full (i - 1)).map d
  let Bslice := if i = 0 then ⊥ else (slice (i - 1)).map d
  let L := B.comap Z.subtype
  let R := Bslice.comap Zslice.subtype

  -- Define coordinatewise bidegree and transverse projections as A-linear maps on CechSpace x.
  let cechBiProj (a₀ : ℤ × ℤ) : CechSpace x →ₗ[A] CechSpace x :=
    { toFun := fun c s => locBiProj G vertical a₀ x hx s (c s)
      map_add' := fun c₁ c₂ => funext fun s => locBiProj_add G vertical a₀ x hx s (c₁ s) (c₂ s)
      map_smul' := fun r c => funext fun s => locBiProj_smul G vertical a₀ x hx s r (c s) }

  let cechTransProj (t₀ : ℤ) : CechSpace x →ₗ[A] CechSpace x :=
    { toFun := fun c s => locTransProj G vertical t₀ x hx s (c s)
      map_add' := fun c₁ c₂ => funext fun s =>
        locTransProj_add G vertical t₀ x hx s (c₁ s) (c₂ s)
      map_smul' := fun r c => funext fun s =>
        locTransProj_smul G vertical t₀ x hx s r (c s) }

  -- Single-coordinate behavior of projections.
  have hbi_single : ∀ (a₀ : ℤ × ℤ) (s : Finset (Fin n)) (v : Localization (cechDenoms x s)),
      cechBiProj a₀ (Pi.single s v) = Pi.single s (locBiProj G vertical a₀ x hx s v) := by
    intro a₀ s v
    ext t
    by_cases hts : t = s
    · subst hts; simp [cechBiProj]
    · simp [cechBiProj, Pi.single_eq_of_ne hts, locBiProj_zero]

  have htrans_single : ∀ (t₀ : ℤ) (s : Finset (Fin n)) (v : Localization (cechDenoms x s)),
      cechTransProj t₀ (Pi.single s v) = Pi.single s (locTransProj G vertical t₀ x hx s v) := by
    intro t₀ s v
    ext t
    by_cases hts : t = s
    · subst hts; simp [cechTransProj]
    · simp [cechTransProj, Pi.single_eq_of_ne hts, locTransProj_zero]

  -- cechBiProj a₀ vanishes on piece j P whenever ¬ P a₀.
  have hbi_vanish : ∀ (j : ℕ) (P : ℤ × ℤ → Prop) (a₀ : ℤ × ℤ), ¬ P a₀ →
      ∀ c ∈ piece j P, cechBiProj a₀ c = 0 := by
    intro j P a₀ hPa₀ c hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨s, u, v, a, b, _, hu, hv, hPa, rfl⟩
      rw [hbi_single]
      have hloc0 : locBiProj G vertical a₀ x hx s (Localization.mk u v) = 0 := by
        unfold locBiProj
        split_ifs with h0
        · rfl
        · have hbd : b = cechDenomDeg G vertical x hx s v :=
            cechDenomDeg_eq_of_mem G vertical x hx s h0 v hv
          have hne : a + b ≠ a₀ + cechDenomDeg G vertical x hx s v := by
            rw [← hbd]
            intro heq
            exact hPa₀ ((add_right_cancel heq) ▸ hPa)
          rw [locBiProjAux_mk, comp_of_mem G hu, if_neg hne, Localization.mk_zero]
      rw [hloc0, Pi.single_zero]
    · simp
    · intro c₁ c₂ _ _ h₁ h₂; rw [(cechBiProj a₀).map_add, h₁, h₂, add_zero]
    · intro r c₁ _ h₁
      rw [(cechBiProj a₀).map_smul, h₁]
      ext s
      change (algebraMap A T r) • (0 : Localization (cechDenoms x s)) = 0
      exact smul_zero _

  -- cechBiProj a₀ maps full j into piece j (fun a => a = a₀).
  have hbi_mem_piece : ∀ (j : ℕ) (a₀ : ℤ × ℤ) (c : CechSpace x),
      c ∈ full j → cechBiProj a₀ c ∈ piece j (fun a => a = a₀) := by
    intro j a₀ c hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨s, z, hs, rfl⟩
      rw [hbi_single]
      refine Localization.ind (fun ⟨u, v⟩ => ?_) z
      by_cases h0 : (0 : T) ∈ cechDenoms x s
      · simp [locBiProj, h0]
      · have hval : locBiProj G vertical a₀ x hx s (Localization.mk u v) =
            Localization.mk (comp G (a₀ + cechDenomDeg G vertical x hx s v) u) v := by
          simp only [locBiProj, h0, ↓reduceIte, locBiProjAux_mk]
        rw [hval]
        exact Submodule.subset_span ⟨s, comp G (a₀ + cechDenomDeg G vertical x hx s v) u, v,
          a₀, cechDenomDeg G vertical x hx s v, hs, comp_mem G _ u,
          cechDenomDeg_mem G vertical x hx s v, rfl, rfl⟩
    · simp
    · intro c₁ c₂ _ _ h₁ h₂; rw [(cechBiProj a₀).map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro r c₁ _ h₁; rw [(cechBiProj a₀).map_smul]; exact Submodule.smul_mem _ r h₁

  -- piece j P ≤ full j.
  have hpiece_le_full : ∀ (j : ℕ) (P : ℤ × ℤ → Prop), piece j P ≤ full j := by
    intro j P
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, u, v, a, b, hs, _, _, _, rfl⟩
    exact Submodule.subset_span ⟨s, Localization.mk u v, hs, rfl⟩

  -- Every element of CechSpace x is a finite sum of its bidegree projections.
  have hbi_decomp : ∀ c : CechSpace x,
      ∃ F : Finset (ℤ × ℤ), ∑ a₀ ∈ F, cechBiProj a₀ c = c := by
    intro c
    choose S hS using fun s : Finset (Fin n) =>
      exists_finset_sum_locBiProj G vertical x hx s (c s)
    refine ⟨Finset.univ.biUnion S, ?_⟩
    ext s
    rw [Finset.sum_apply]
    exact hS s _ (Finset.subset_biUnion_of_mem S (Finset.mem_univ s))

  -- Key identity 1: slice i ⊓ along i = piece i (fun a => a = k).
  have hpiece_eq : slice i ⊓ along i = piece i (fun a => a = k) := by
    apply le_antisymm
    · intro c hc
      rcases hc with ⟨hc_slice, hc_along⟩
      rcases hbi_decomp c with ⟨F, hF⟩
      have hterm : ∀ a₀ ∈ F, a₀ ≠ k → cechBiProj a₀ c = 0 := by
        intro a₀ _ hne
        by_cases h1 : transverse vertical a₀ = transverse vertical k
        · have h2 : transverse (!vertical) a₀ ≠ transverse (!vertical) k :=
            fun h2 => hne (eq_of_transverse_eq vertical h1 h2)
          exact hbi_vanish i _ a₀ h2 c hc_along
        · exact hbi_vanish i _ a₀ h1 c hc_slice
      by_cases hkF : k ∈ F
      · have hck : c = cechBiProj k c := by
          conv_lhs => rw [← hF]
          exact Finset.sum_eq_single k (fun a₀ ha₀ hne => hterm a₀ ha₀ hne)
            (fun h => absurd hkF h)
        rw [hck]
        exact hbi_mem_piece i k c (hpiece_le_full i _ hc_slice)
      · have hc0 : c = 0 := by
          rw [← hF]
          exact Finset.sum_eq_zero fun a₀ ha₀ => hterm a₀ ha₀ (fun h => hkF (h ▸ ha₀))
        rw [hc0]
        exact Submodule.zero_mem _
    · refine le_inf ?_ ?_
      · refine Submodule.span_mono ?_
        rintro _ ⟨s, u, v, a, b, hs, hu, hv, ha, rfl⟩
        exact ⟨s, u, v, a, b, hs, hu, hv, by rw [ha], rfl⟩
      · refine Submodule.span_mono ?_
        rintro _ ⟨s, u, v, a, b, hs, hu, hv, ha, rfl⟩
        exact ⟨s, u, v, a, b, hs, hu, hv, by rw [ha], rfl⟩

  have hZ : Zslice = Z := by
    change (slice i ⊓ along i) ⊓ d.ker = piece i (fun a => a = k) ⊓ d.ker
    rw [hpiece_eq]

  -- cechTransProj commutes with d.
  have htrans_comm_d : ∀ (t₀ : ℤ) (c : CechSpace x),
      cechTransProj t₀ (d c) = d (cechTransProj t₀ c) := by
    intro t₀ c
    ext s
    change locTransProj G vertical t₀ x hx s ((cechDifferential x c) s) =
      (cechDifferential x (cechTransProj t₀ c)) s
    simp only [cechDifferential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.proj_apply]
    have hsum : ∀ (S' : Finset (Fin n)) (f : Fin n → Localization (cechDenoms x s)),
        locTransProj G vertical t₀ x hx s (∑ j ∈ S', f j) =
          ∑ j ∈ S', locTransProj G vertical t₀ x hx s (f j) := by
      intro S' f
      induction S' using Finset.induction_on with
      | empty => simpa using locTransProj_zero G vertical t₀ x hx s
      | insert j s' hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj,
          locTransProj_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsign : (-1 : T) ^ (s.filter fun m => m < j).card =
        algebraMap A T ((-1 : A) ^ (s.filter fun m => m < j).card) := by
      simp
    rw [hsign, locTransProj_smul, locTransProj_cechRestriction]
    rfl

  -- cechTransProj t₀ maps full j into piece j (fun a => transverse vertical a = t₀).
  have htrans_mem_piece : ∀ (j : ℕ) (t₀ : ℤ) (c : CechSpace x),
      c ∈ full j → cechTransProj t₀ c ∈ piece j (fun a => transverse vertical a = t₀) := by
    intro j t₀ c hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨s, z, hs, rfl⟩
      rw [htrans_single]
      refine Localization.ind (fun ⟨u, v⟩ => ?_) z
      rw [locTransProj_mk]
      refine DirectSum.Decomposition.inductionOn G ?_ ?_ ?_ u
      · simp [Localization.mk_zero]
      · intro idx y
        rw [transSum_of_mem G vertical t₀ y.2]
        split_ifs with hidx
        · rcases cechDenoms_homogeneous G vertical x hx s v.2 with ⟨b, hb, hvb⟩
          refine Submodule.subset_span ⟨s, (y : T), v, idx - b, b, hs, ?_, hvb, ?_, rfl⟩
          · rw [sub_add_cancel]; exact y.2
          · dsimp only; rw [transverse_sub, hidx, hb, sub_zero]
        · simp [Localization.mk_zero]
      · intro u₁ u₂ h₁ h₂
        have hadd : Localization.mk (transSum G vertical t₀ (u₁ + u₂)) v =
            Localization.mk (transSum G vertical t₀ u₁) v +
            Localization.mk (transSum G vertical t₀ u₂) v := by
          rw [map_add, Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul]
          ring
        rw [hadd, Pi.single_add]
        exact Submodule.add_mem _ h₁ h₂
    · simp
    · intro c₁ c₂ _ _ h₁ h₂; rw [(cechTransProj t₀).map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro r c₁ _ h₁; rw [(cechTransProj t₀).map_smul]; exact Submodule.smul_mem _ r h₁

  -- cechTransProj (transverse vertical k) fixes every element of slice j.
  have htrans_fix_slice : ∀ (j : ℕ) (c : CechSpace x),
      c ∈ slice j → cechTransProj (transverse vertical k) c = c := by
    intro j c hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨s, u, v, a, b, _, hu, hv, ha, rfl⟩
      rw [htrans_single, locTransProj_mk]
      by_cases hv0 : (v : T) = 0
      · rw [loc_mk_eq_zero_of_denom_zero _ v hv0, loc_mk_eq_zero_of_denom_zero _ v hv0]
      · rcases cechDenoms_homogeneous G vertical x hx s v.2 with ⟨b', hb', hvb'⟩
        have hbb' : b = b' := eq_of_mem_of_ne_zero G hv hvb' hv0
        have htr : transverse vertical (a + b) = transverse vertical k := by
          rw [transverse_add, ha, hbb', hb', add_zero]
        rw [transSum_of_mem G vertical (transverse vertical k) hu, if_pos htr]
    · simp
    · intro c₁ c₂ _ _ h₁ h₂; rw [(cechTransProj (transverse vertical k)).map_add, h₁, h₂]
    · intro r c₁ _ h₁; rw [(cechTransProj (transverse vertical k)).map_smul, h₁]

  -- Key identity 2: for c ∈ Z, c ∈ Bslice ↔ c ∈ B.
  have hB_iff : ∀ c ∈ Z, c ∈ Bslice ↔ c ∈ B := by
    intro c hcZ
    by_cases hi : i = 0
    · simp [Bslice, B, hi]
    · simp only [Bslice, B, hi, ↓reduceIte]
      constructor
      · intro hc; exact Submodule.map_mono (hpiece_le_full (i - 1) _) hc
      · rintro ⟨u, hu, rfl⟩
        have hc_slice : d u ∈ slice i := (hpiece_eq.symm ▸ hcZ.1).1
        have hfix : cechTransProj (transverse vertical k) (d u) = d u :=
          htrans_fix_slice i (d u) hc_slice
        refine ⟨cechTransProj (transverse vertical k) u,
          htrans_mem_piece (i - 1) (transverse vertical k) u hu, ?_⟩
        rw [← htrans_comm_d, hfix]

  -- Build the A-linear equivalence (↥Zslice ⧸ R) ≃ₗ[A] (↥Z ⧸ L).
  refine ⟨?_, ?_⟩
  · let φ : ↥Zslice ≃ₗ[A] ↥Z := LinearEquiv.ofEq Zslice Z hZ
    have hRL : R.map φ.toLinearMap = L := by
      ext ⟨c, hcZ⟩
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, Subtype.exists]
      constructor
      · rintro ⟨c', hc'Zs, hc'R, hEq⟩
        have hcc' : c' = c := congrArg Subtype.val hEq
        subst hcc'
        exact (hB_iff c' hcZ).mp hc'R
      · intro hcL
        refine ⟨c, hZ.symm ▸ hcZ, (hB_iff c hcZ).mpr hcL, rfl⟩
    let e : (↥Zslice ⧸ R) ≃ₗ[A] (↥Z ⧸ L) := Submodule.Quotient.equiv R L φ hRL
    refine ⟨e, fun z => ⟨φ z, rfl, ?_⟩⟩
    rfl
  · -- Negative transverse degree vanishing.
    intro hlt
    have hpiece_bot : piece i (fun a => a = k) = ⊥ := by
      rw [eq_bot_iff]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, u, v, a, b, _, hu, hv, ha, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot]
      by_cases hv0 : (v : T) = 0
      · rw [loc_mk_eq_zero_of_denom_zero u v hv0, Pi.single_zero]
      · rcases cechDenoms_homogeneous G vertical x hx s v.2 with ⟨b', hb', hvb'⟩
        have hbb' : b = b' := eq_of_mem_of_ne_zero G hv hvb' hv0
        have htr : transverse vertical (a + b) < 0 := by
          rw [transverse_add, ha, hbb', hb', add_zero]
          exact hlt
        have hGbot : G (a + b) = ⊥ := by
          cases vertical
          · simp only [transverse, Bool.false_eq_true, ↓reduceIte] at htr
            exact hneg (a + b).1 (a + b).2 (Or.inr htr)
          · simp only [transverse, ↓reduceIte] at htr
            exact hneg (a + b).1 (a + b).2 (Or.inl htr)
        have hu0 : u = 0 := by
          rw [hGbot, Submodule.mem_bot] at hu
          exact hu
        rw [hu0, Localization.mk_zero, Pi.single_zero]
    have hZbot : Z = ⊥ := by
      change piece i (fun a => a = k) ⊓ d.ker = ⊥
      rw [hpiece_bot, bot_inf_eq]
    have : Subsingleton ↥Z := by
      refine ⟨fun z₁ z₂ => Subtype.ext ?_⟩
      have hz₁ : (z₁ : CechSpace x) = 0 := (Submodule.mem_bot A).mp (hZbot ▸ z₁.2)
      have hz₂ : (z₂ : CechSpace x) = 0 := (Submodule.mem_bot A).mp (hZbot ▸ z₂.2)
      rw [hz₁, hz₂]
    exact Function.Surjective.subsingleton (Submodule.mkQ_surjective L)

end GradedLocalization

end OMA.Mo172613Proof

theorem OMA.solution : type_of% @OMA.S_mo_172613.main := by
  intro A T _ _ _ _ _ _ G _ _ _ hneg _ n₁ n₂ x₁ x₂ hx₁ hx₂ p q i
  exact ⟨OMA.Mo172613Proof.axisComparison_of_generators G false hneg x₁ hx₁.1 i (p, q),
    OMA.Mo172613Proof.axisComparison_of_generators G true hneg x₂ hx₂.1 i (p, q)⟩
