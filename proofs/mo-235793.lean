import OMAStatements.S_mo_235793

namespace OMA.X_mo_235793
open OMA.S_mo_235793

instance ns8 : Zsqrtd.Nonsquare 8 := ⟨fun n h => by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;> omega
  · nlinarith⟩

instance ns2 : Zsqrtd.Nonsquare 2 := ⟨fun n h => by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> omega
  · nlinarith⟩

/-- The order Z[sqrt 8], the coordinate ring of an arithmetic cusp. -/
abbrev R8 := Zsqrtd ((8 : ℕ) : ℤ)
/-- Its normalization Z[sqrt 2]. -/
abbrev S2 := Zsqrtd ((2 : ℕ) : ℤ)

lemma noeth : IsNoetherianRing R8 := by
  refine isNoetherianRing_of_surjective (Polynomial ℤ) R8
    (Polynomial.eval₂RingHom (Int.castRingHom R8) Zsqrtd.sqrtd) ?_
  intro z
  refine ⟨Polynomial.C z.re + Polynomial.C z.im * Polynomial.X, ?_⟩
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
  ext <;> simp

/-- The inclusion sending sqrt 8 to 2 sqrt 2. -/
def iR : R8 →+* S2 := Zsqrtd.lift ⟨⟨0, 2⟩, by ext <;> simp⟩

@[simp] lemma iR_re (z : R8) : (iR z).re = z.re := by
  simp [iR, Zsqrtd.lift_apply_apply]

@[simp] lemma iR_im (z : R8) : (iR z).im = 2 * z.im := by
  simp [iR, Zsqrtd.lift_apply_apply, mul_comm]

lemma iR_inj : Function.Injective iR := by
  intro x y h
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  rw [iR_re, iR_re] at h1
  rw [iR_im, iR_im] at h2
  ext
  · exact h1
  · omega

/-- The maximal ideal (2, sqrt 8). -/
def m : Ideal R8 where
  carrier := {z | 2 ∣ z.re}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Zsqrtd.re_add] at *
    exact dvd_add hx hy
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Zsqrtd.re_mul] at *
    obtain ⟨k, hk⟩ := hx
    exact ⟨r.re * k + 4 * r.im * x.im, by rw [hk]; push_cast; ring⟩

lemma mem_m (z : R8) : z ∈ m ↔ 2 ∣ z.re := Iff.rfl

lemma m_max : m.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_m]; simp
  · intro J x hJ hx hxJ
    rw [mem_m] at hx
    have h1 : x - 1 ∈ m := by
      rw [mem_m]
      simp only [Zsqrtd.re_sub, Zsqrtd.re_one]
      omega
    have h2 : x - (x - 1) ∈ J := J.sub_mem hxJ (hJ h1)
    simpa using h2

lemma im_even_of_mem_sq (z : R8) (hz : z ∈ m ^ (1 + 1)) : 2 ∣ z.im := by
  rw [show (1 + 1) = 2 from rfl, pow_two] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    rw [mem_m] at hx hy
    simp only [Zsqrtd.im_mul]
    exact dvd_add (Dvd.dvd.mul_right hx _) (Dvd.dvd.mul_left hy _)
  · intro x y hx hy
    simp only [Zsqrtd.im_add]
    exact dvd_add hx hy

/-- The abstract obstruction: if a squared is a multiple of f in the chart but a itself is not,
the claimed product formula with exponent one fails. -/
lemma key {S : Type} [CommRing S] (B : Subring S) (s a f : S) (hs : s ∈ B) (ha : a ∈ B)
    (hf : f ∈ B) (h1 : a * a = f * s) (h2 : ∀ c : S, a ≠ f * c) :
    Ideal.span {(⟨f, hf⟩ : B)} ≠
      saturation (Ideal.span {(⟨f, hf⟩ : B)}) ⟨a, ha⟩ * (Ideal.span {(⟨a, ha⟩ : B)}) ^ 1 := by
  intro heq
  have hone : (1 : B) ∈ saturation (Ideal.span {(⟨f, hf⟩ : B)}) ⟨a, ha⟩ := by
    refine ⟨2, ?_⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
    simp [pow_two, h1]
  have hmem : (⟨a, ha⟩ : B) ∈
      saturation (Ideal.span {(⟨f, hf⟩ : B)}) ⟨a, ha⟩ * (Ideal.span {(⟨a, ha⟩ : B)}) ^ 1 := by
    rw [pow_one]
    have := Ideal.mul_mem_mul hone (Ideal.mem_span_singleton_self (⟨a, ha⟩ : B))
    simpa using this
  rw [← heq, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact h2 c.1 (by simpa using congrArg Subtype.val hc)

end OMA.X_mo_235793

open OMA.S_mo_235793 OMA.X_mo_235793 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235793.main) := by
  intro h
  have hsm : (Zsqrtd.sqrtd : R8) ∈ m := by rw [mem_m]; simp
  have h2m : (2 : R8) ∈ m := by rw [mem_m]; simp
  have hnoeth := noeth
  have hx := h R8 S2 iR iR_inj m m_max 2 Zsqrtd.sqrtd h2m
    (by intro e; have := congrArg Zsqrtd.re e; simp at this)
    hsm
    (by intro e; have := congrArg Zsqrtd.im e; simp at this)
    (by
      intro x hx
      rw [mem_m] at hx
      obtain ⟨k, hk⟩ := hx
      refine ⟨⟨k, x.im⟩, ?_⟩
      ext
      · simp [hk]
      · simp)
    1 (by rw [pow_one]; exact hsm)
    (by
      intro hc
      have := im_even_of_mem_sq _ hc
      simp at this)
  refine key _ (⟨0, 1⟩ : S2) (iR 2) (iR Zsqrtd.sqrtd) ?_ _ _ ?_ ?_ hx
  · refine Subring.subset_closure (Or.inr ⟨Zsqrtd.sqrtd, hsm, ?_⟩)
    ext
    · simp
    · simp
  · ext
    · simp [iR_re, iR_im]
    · simp [iR_re, iR_im]
  · intro c e
    have := congrArg Zsqrtd.re e
    simp [iR_re, iR_im] at this
    omega
