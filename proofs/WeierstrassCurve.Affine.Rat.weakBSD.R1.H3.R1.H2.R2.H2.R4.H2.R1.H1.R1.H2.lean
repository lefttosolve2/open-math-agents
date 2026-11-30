import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1
import Mathlib

namespace OMAThinABsd1

abbrev G := GaussianInt

lemma norm_eq (z : G) : z.norm = z.re * z.re + z.im * z.im := by
  unfold Zsqrtd.norm
  ring

lemma norm_nonneg' (z : G) : 0 ≤ z.norm := by
  rw [norm_eq]; nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

lemma norm_zero_iff (z : G) : z.norm = 0 ↔ z = 0 := by
  rw [norm_eq]
  constructor
  · intro h
    have h1 : z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    have h2 : z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    exact Zsqrtd.ext (by simp [h1]) (by simp [h2])
  · rintro rfl
    simp

lemma bound (x y n : ℤ) (h : x * x + y * y = n) : -n ≤ x ∧ x ≤ n := by
  constructor <;> nlinarith [Int.le_self_sq x, Int.le_self_sq (-x), mul_self_nonneg y]

def S (n : ℕ) : Finset G :=
  (((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).image
    (fun p => (⟨p.1, p.2⟩ : G))).filter (fun z => z.norm = n)

lemma mem_S (n : ℕ) (z : G) : z ∈ S n ↔ z.norm = n := by
  unfold S
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Prod.exists]
  constructor
  · exact fun h => h.2
  · intro h
    have h' := h
    rw [norm_eq] at h'
    have h2 : z.im * z.im + z.re * z.re = n := by linarith
    obtain ⟨b1, b2⟩ := bound z.re z.im n h'
    obtain ⟨b3, b4⟩ := bound z.im z.re n h2
    exact ⟨⟨z.re, z.im, ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩, rfl⟩, h⟩

lemma isCoprime_of (a b : ℕ) (hab : Nat.Coprime a b) (x y : G)
    (hx : x.norm = a) (hy : y.norm = b) : IsCoprime x y := by
  obtain ⟨g, hg⟩ : ∃ g, g = EuclideanDomain.gcd x y := ⟨_, rfl⟩
  have h1 : g ∣ x := by rw [hg]; exact EuclideanDomain.gcd_dvd_left x y
  have h2 : g ∣ y := by rw [hg]; exact EuclideanDomain.gcd_dvd_right x y
  have n1 : g.norm ∣ x.norm := by
    obtain ⟨c, hc⟩ := h1
    exact ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
  have n2 : g.norm ∣ y.norm := by
    obtain ⟨c, hc⟩ := h2
    exact ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
  rw [hx] at n1
  rw [hy] at n2
  have hc : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hu : IsUnit g.norm := hc.isUnit_of_dvd' n1 n2
  have hgu : IsUnit g := (Zsqrtd.isUnit_iff_norm_isUnit g).2 hu
  have hb := EuclideanDomain.gcd_eq_gcd_ab x y
  obtain ⟨v, hv⟩ := hgu
  refine ⟨EuclideanDomain.gcdA x y * ↑v⁻¹, EuclideanDomain.gcdB x y * ↑v⁻¹, ?_⟩
  have e : (EuclideanDomain.gcdA x y * ↑v⁻¹) * x + (EuclideanDomain.gcdB x y * ↑v⁻¹) * y
      = (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) * ↑v⁻¹ := by ring
  rw [e, ← hb, ← hg, ← hv]
  simp

lemma assoc_aux (a b : ℕ) (hab : Nat.Coprime a b) (x y x' y' : G)
    (hx : x.norm = a) (hx' : x'.norm = a) (hy : y.norm = b) (hy' : y'.norm = b)
    (ha : a ≠ 0) (hxy : x * y = x' * y') : ∃ u : G, u.norm = 1 ∧ x' = u * x := by
  have hx0 : x ≠ 0 := by
    intro h
    have h0 : x.norm = 0 := (norm_zero_iff x).2 h
    exact ha (by exact_mod_cast hx.symm.trans h0)
  have c1 : IsCoprime x y' := isCoprime_of a b hab x y' hx hy'
  have c2 : IsCoprime x' y := isCoprime_of a b hab x' y hx' hy
  have d1 : x ∣ x' := c1.dvd_of_dvd_mul_right (Dvd.intro y hxy)
  have d2 : x' ∣ x := c2.dvd_of_dvd_mul_right (Dvd.intro y' hxy.symm)
  obtain ⟨c, hc⟩ := d1
  obtain ⟨e, he⟩ := d2
  have hce : c * e = 1 := by
    have : x * (c * e) = x * 1 := by
      calc x * (c * e) = (x * c) * e := by ring
        _ = x' * e := by rw [← hc]
        _ = x := he.symm
        _ = x * 1 := by ring
    exact mul_left_cancel₀ hx0 this
  have hunit : IsUnit c := ⟨⟨c, e, hce, by rw [mul_comm]; exact hce⟩, rfl⟩
  have hn : IsUnit c.norm := (Zsqrtd.isUnit_iff_norm_isUnit c).1 hunit
  have hn1 : c.norm = 1 := by
    rcases Int.isUnit_iff.1 hn with h | h
    · exact h
    · have := norm_nonneg' c
      omega
  exact ⟨c, hn1, by rw [hc]; ring⟩

lemma split_aux (a b : ℕ) (hab : Nat.Coprime a b) (ha : a ≠ 0) (w : G)
    (hw : w.norm = ((a * b : ℕ) : ℤ)) :
    ∃ z1 z2 : G, z1.norm = a ∧ z2.norm = b ∧ z1 * z2 = w := by
  obtain ⟨d, hd⟩ : ∃ d, d = EuclideanDomain.gcd w (a : G) := ⟨_, rfl⟩
  have hbez : d = w * EuclideanDomain.gcdA w (a : G) + (a : G) * EuclideanDomain.gcdB w (a : G) := by
    rw [hd]; exact EuclideanDomain.gcd_eq_gcd_ab w (a : G)
  have hdw : d ∣ w := by rw [hd]; exact EuclideanDomain.gcd_dvd_left w (a : G)
  have hda : d ∣ (a : G) := by rw [hd]; exact EuclideanDomain.gcd_dvd_right w (a : G)
  obtain ⟨A, hA⟩ : ∃ A, A = EuclideanDomain.gcdA w (a : G) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = EuclideanDomain.gcdB w (a : G) := ⟨_, rfl⟩
  rw [← hA, ← hB] at hbez
  have hs : star d = star A * star w + star B * (a : G) := by
    rw [hbez]; simp [star_add, star_mul]
  have hwb : w * star w = (a : G) * (b : G) := by
    have h := Zsqrtd.norm_eq_mul_conj w
    rw [hw] at h
    push_cast at h
    exact h.symm
  have key : ((d.norm : ℤ) : G) = (a : G) *
      ((b : G) * (A * star A) + (w * A * star B + B * star w * star A + (a : G) * B * star B)) := by
    rw [Zsqrtd.norm_eq_mul_conj d]
    linear_combination (star d) * hbez + (w * A + (a : G) * B) * hs + (A * star A) * hwb
  have hd1 : (a : ℤ) ∣ d.norm := by
    obtain ⟨c, hc⟩ : ∃ c : G, ((d.norm : ℤ) : G) = (a : G) * c := ⟨_, key⟩
    have := congrArg Zsqrtd.re hc
    exact ⟨c.re, by simpa using this⟩
  have hna : ((a : G)).norm = (a : ℤ) * a := by simp [Zsqrtd.norm]
  have hdd1 : d.norm ∣ (a : ℤ) * a := by
    obtain ⟨c1, hc1⟩ := hda
    have := congrArg Zsqrtd.norm hc1
    rw [Zsqrtd.norm_mul, hna] at this
    exact ⟨c1.norm, this⟩
  obtain ⟨z2, hz2⟩ := hdw
  have hnw := congrArg Zsqrtd.norm hz2
  rw [Zsqrtd.norm_mul, hw] at hnw
  have hdd2 : d.norm ∣ (a : ℤ) * b := by
    refine ⟨z2.norm, ?_⟩
    rw [← hnw]; push_cast; ring
  have hc : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  obtain ⟨u, v, huv⟩ := hc
  have hexp : (a : ℤ) = u * ((a : ℤ) * a) + v * ((a : ℤ) * b) := by
    linear_combination (a : ℤ) * huv.symm
  have hd2 : d.norm ∣ (a : ℤ) := by
    rw [hexp]
    exact dvd_add (Dvd.dvd.mul_left hdd1 u) (Dvd.dvd.mul_left hdd2 v)
  have hdn : d.norm = a := Int.dvd_antisymm (norm_nonneg' d) (by positivity) hd2 hd1
  refine ⟨d, z2, hdn, ?_, hz2.symm⟩
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha
  rw [hdn] at hnw
  have : (a : ℤ) * z2.norm = (a : ℤ) * b := by rw [← hnw]; push_cast; ring
  exact mul_left_cancel₀ ha' this

lemma card_S1 : (S 1).card = 4 := by
  first
  | decide
  | rfl

lemma T_mul (f : G → ℂ) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hu : ∀ u : G, u.norm = 1 → f u = 1)
    (a b : ℕ) (hab : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ z ∈ S a, f z) * (∑ z ∈ S b, f z) = 4 * ∑ z ∈ S (a * b), f z := by
  classical
  have hsurj : ∀ w ∈ S (a * b), ∃ p ∈ S a ×ˢ S b, p.1 * p.2 = w := by
    intro w hw
    rw [mem_S] at hw
    obtain ⟨z1, z2, h1, h2, h3⟩ := split_aux a b hab ha w hw
    exact ⟨(z1, z2), Finset.mem_product.2 ⟨(mem_S a z1).2 h1, (mem_S b z2).2 h2⟩, h3⟩
  choose! r hr using hsurj
  have hst : ∀ u : G, u.norm = 1 → u * star u = 1 := by
    intro u h
    have h' := Zsqrtd.norm_eq_mul_conj u
    rw [h, Int.cast_one] at h'
    exact h'.symm
  have hstn : ∀ u : G, u.norm = 1 → (star u).norm = 1 := by
    intro u h
    have h' := congrArg Zsqrtd.norm (hst u h)
    rw [Zsqrtd.norm_mul, h] at h'
    simpa [Zsqrtd.norm] using h'
  have hS1 : ∀ u ∈ S 1, u.norm = 1 := fun u hu => by simpa using (mem_S 1 u).1 hu
  have hrn : ∀ w ∈ S (a * b), (r w).1.norm = a ∧ (r w).2.norm = b := by
    intro w hw
    have := (hr w hw).1
    rw [Finset.mem_product, mem_S, mem_S] at this
    exact this
  have hr0 : ∀ w ∈ S (a * b), (r w).1 ≠ 0 := by
    intro w hw h0
    have := (hrn w hw).1
    rw [h0] at this
    have h00 : (0 : G).norm = 0 := by simp [Zsqrtd.norm]
    rw [h00] at this
    exact ha (by exact_mod_cast this.symm)
  have hsum : ∑ p ∈ S a ×ˢ S b, f (p.1 * p.2) = ∑ p ∈ S 1 ×ˢ S (a * b), f p.2 := by
    symm
    refine Finset.sum_bij (fun (q : G × G) _ => (q.1 * (r q.2).1, star q.1 * (r q.2).2))
      ?_ ?_ ?_ ?_
    · rintro ⟨u, w⟩ hq
      have hq' := Finset.mem_product.1 hq
      have hu1 : u.norm = 1 := hS1 u hq'.1
      have hw := hq'.2
      have hn := hrn w hw
      simp only [Finset.mem_product, mem_S, Zsqrtd.norm_mul]
      rw [hu1, hn.1, hstn u hu1, hn.2]
      simp
    · rintro ⟨u, w⟩ hq ⟨u', w'⟩ hq' h
      have hq1 := Finset.mem_product.1 hq
      have hq2 := Finset.mem_product.1 hq'
      have hu1 : u.norm = 1 := hS1 u hq1.1
      have hu1' : u'.norm = 1 := hS1 u' hq2.1
      have hw := hq1.2
      have hw' := hq2.2
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hww : w = w' := by
        rw [← (hr w hw).2, ← (hr w' hw').2]
        calc (r w).1 * (r w).2 = (u * (r w).1) * (star u * (r w).2) := by
              linear_combination (-((r w).1 * (r w).2)) * hst u hu1
          _ = (u' * (r w').1) * (star u' * (r w').2) := by rw [h1, h2]
          _ = (r w').1 * (r w').2 := by
              linear_combination ((r w').1 * (r w').2) * hst u' hu1'
      subst hww
      have : u = u' := mul_right_cancel₀ (hr0 w hw) h1
      subst this
      rfl
    · rintro ⟨x, y⟩ hq
      have hq' := Finset.mem_product.1 hq
      have hx := (mem_S a x).1 hq'.1
      have hy := (mem_S b y).1 hq'.2
      obtain ⟨w, hwd⟩ : ∃ w, w = x * y := ⟨_, rfl⟩
      have hw : w ∈ S (a * b) := by
        rw [mem_S, hwd, Zsqrtd.norm_mul, hx, hy]
        norm_cast
      have hn := hrn w hw
      have hprod : (r w).1 * (r w).2 = x * y := by rw [← hwd]; exact (hr w hw).2
      obtain ⟨u, hu1, hxu⟩ := assoc_aux a b hab (r w).1 (r w).2 x y hn.1 hx hn.2 hy ha hprod
      have e : (r w).2 = u * y := by
        refine mul_left_cancel₀ (hr0 w hw) ?_
        rw [hprod, hxu]; ring
      refine ⟨(u, w), Finset.mem_product.2 ⟨(mem_S 1 u).2 (by simpa using hu1), hw⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · exact hxu.symm
      · show star u * (r w).2 = y
        rw [e]
        linear_combination y * hst u hu1
    · rintro ⟨u, w⟩ hq
      have hq' := Finset.mem_product.1 hq
      have hu1 : u.norm = 1 := hS1 u hq'.1
      have hw := hq'.2
      show f w = f ((u * (r w).1) * (star u * (r w).2))
      have h := (hr w hw).2
      have e : (u * (r w).1) * (star u * (r w).2) = w := by
        linear_combination ((r w).1 * (r w).2) * hst u hu1 + h
      rw [e]
  have e1 : (∑ z ∈ S a, f z) * (∑ z ∈ S b, f z) = ∑ p ∈ S a ×ˢ S b, f (p.1 * p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl (fun p _ => (hmul p.1 p.2).symm)
  rw [e1, hsum, Finset.sum_product]
  simp [Finset.sum_const, card_S1, nsmul_eq_mul]

end OMAThinABsd1

open OMAThinABsd1 in
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1.H2 := by
  intro m hm h4 χ q hu b
  obtain ⟨f, hf⟩ : ∃ f : G → ℂ, ∀ z, f z = χ (q z) * GaussianInt.toComplex z :=
    ⟨_, fun _ => rfl⟩
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    rw [hf, hf, hf, map_mul q, map_mul χ, map_mul GaussianInt.toComplex]
    ring
  have hunit : ∀ u : G, u.norm = 1 → f u = 1 := by
    intro u h
    have hU : IsUnit u := (Zsqrtd.isUnit_iff_norm_isUnit u).2 (by rw [h]; exact isUnit_one)
    obtain ⟨v, rfl⟩ := hU
    rw [hf]
    exact hu v
  have f0 : f 0 = 0 := by rw [hf]; simp
  have hb : ∀ n : ℕ, b n = (∑ z ∈ S n, f z) / 4 := by
    intro n
    have hts : ∑' z : G, (if z.norm = (n : ℤ) then f z else 0) = ∑ z ∈ S n, f z := by
      rw [tsum_eq_sum (s := S n)]
      · exact Finset.sum_congr rfl (fun z hz => if_pos ((mem_S n z).1 hz))
      · intro z hz
        exact if_neg (fun h => hz ((mem_S n z).2 h))
    show (∑' z : G, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.toComplex z else 0) / 4 = _
    simp only [← hf]
    rw [hts]
  have hT0 : ∑ z ∈ S 0, f z = 0 := by
    refine Finset.sum_eq_zero (fun z hz => ?_)
    have h := (mem_S 0 z).1 hz
    have h' : z.norm = 0 := by simpa using h
    rw [(norm_zero_iff z).1 h']
    exact f0
  refine ⟨?_, ?_⟩
  · rw [hb]
    have : ∑ z ∈ S 1, f z = 4 := by
      rw [Finset.sum_congr rfl (fun z hz => hunit z (by simpa using (mem_S 1 z).1 hz))]
      simp [Finset.sum_const, card_S1]
    rw [this]
    norm_num
  · intro a b' hab
    by_cases ha : a = 0
    · subst ha
      rw [Nat.zero_mul, hb 0, hT0]
      simp
    by_cases hb' : b' = 0
    · subst hb'
      rw [Nat.mul_zero, hb 0, hT0]
      simp
    have hT := T_mul f hmul hunit a b' hab ha hb'
    rw [hb, hb, hb]
    linear_combination (-(1 : ℂ) / 16) * hT
