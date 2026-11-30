import OMAStatements.S_mo_435603
import Mathlib

/-!
# mo-435603: second moment of the first return time on a finite tree

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/435603

Proof. Write `B = branchSum f`, `c = count f`, `w = width f`. By induction on the
forest we compute `B 1 = w`, `B' 1 = 2c - w`, and `B'' 1 = T f`, where
`T (cons k s) = 8 c_k^2 + 8 c_k - 2 w_k + T k + T s`.  To take the second derivative
we carry an explicit first-derivative function `B1 f` valid near `z = 1`.
Then `w * secondMoment f = 6c - 2w + T f =: F f`, and
`F (cons k s) = F k + F s + 8 c_k^2 + 8 c_k + 4`, so with `g x = (8x^3+4x)/3`
we get `g (a+1) = g a + 8a^2 + 8a + 4` (equality on paths) and superadditivity of `g`
gives `F f ≤ g (count f)`.
-/

open OMA.S_mo_435603 Filter Topology

namespace OMA.P435603

noncomputable def B1 : Forest → ℝ → ℝ
  | .nil => fun _ => 0
  | .cons k s => fun z =>
      (((width k:ℝ)+1+(-1)*(z*branchSum k z)) - z * (-(branchSum k z + z * B1 k z))) /
        ((width k:ℝ)+1+(-1)*(z*branchSum k z))^2 + B1 s z

noncomputable def T : Forest → ℝ
  | .nil => 0
  | .cons k s => 8*(count k:ℝ)^2+8*(count k:ℝ)-2*(width k:ℝ)+T k + T s

lemma step1 (w : ℝ) (B : ℝ → ℝ) (b z : ℝ) (hB : HasDerivAt B b z)
    (hne : w+1+(-1)*(z*B z) ≠ 0) :
    HasDerivAt (fun y => y*(w+1+(-1)*(y*B y))⁻¹)
      (((w+1+(-1)*(z*B z)) - z*(-(B z + z*b)))/(w+1+(-1)*(z*B z))^2) z := by
  have h1 : HasDerivAt (fun y => y * B y) (1 * B z + z * b) z := (hasDerivAt_id' z).mul hB
  have hD : HasDerivAt (fun y => w+1+(-1)*(y*B y)) (-(B z + z*b)) z :=
    ((h1.const_mul (-1)).const_add (w+1)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun y => y*(w+1+(-1)*(y*B y))⁻¹)
      (1 * (w+1+(-1)*(z*B z))⁻¹ + z * (-(-(B z + z*b)) / (w+1+(-1)*(z*B z))^2)) z :=
    (hasDerivAt_id' z).mul (hD.inv hne)
  refine h3.congr_deriv ?_
  field_simp
  ring

lemma step2 (w c t : ℝ) (B B1 : ℝ → ℝ) (hB : HasDerivAt B (2*c-w) 1)
    (hB1 : HasDerivAt B1 t 1) (h0 : B 1 = w) (h1 : B1 1 = 2*c-w) :
    HasDerivAt (fun z => ((w+1+(-1)*(z*B z)) - z*(-(B z + z*B1 z)))/(w+1+(-1)*(z*B z))^2)
      (8*c^2+8*c-2*w+t) 1 := by
  have hD1 : w+1+(-1)*(1*B 1) = 1 := by rw [h0]; ring
  have e1 : HasDerivAt (fun y => y * B y) (1 * B 1 + 1 * (2*c-w)) 1 :=
    (hasDerivAt_id' (1:ℝ)).mul hB
  have hD : HasDerivAt (fun y => w+1+(-1)*(y*B y)) (-(2*c)) 1 :=
    ((e1.const_mul (-1)).const_add (w+1)).congr_deriv (by rw [h0]; ring)
  have e2 : HasDerivAt (fun y => y * B1 y) (1 * B1 1 + 1 * t) 1 :=
    (hasDerivAt_id' (1:ℝ)).mul hB1
  have e3 : HasDerivAt (fun y => -(B y + y * B1 y)) (-((2*c-w) + (1 * B1 1 + 1 * t))) 1 :=
    (hB.add e2).neg
  have e4 : HasDerivAt (fun y => y * (-(B y + y * B1 y)))
      (1 * (-(B 1 + 1 * B1 1)) + 1 * (-((2*c-w) + (1 * B1 1 + 1 * t)))) 1 :=
    (hasDerivAt_id' (1:ℝ)).mul e3
  have hN : HasDerivAt (fun z => (w+1+(-1)*(z*B z)) - z*(-(B z + z*B1 z)))
      (4*c-2*w+t) 1 := (hD.sub e4).congr_deriv (by rw [h0, h1]; ring)
  have hP : HasDerivAt (fun y => (w+1+(-1)*(y*B y))^2)
      (((2:ℕ):ℝ) * (w+1+(-1)*(1*B 1))^(2-1) * (-(2*c))) 1 := hD.pow 2
  have hne : (w+1+(-1)*(1*B 1))^2 ≠ 0 := by rw [hD1]; norm_num
  have hQ : HasDerivAt
      (fun z => ((w+1+(-1)*(z*B z)) - z*(-(B z + z*B1 z)))/(w+1+(-1)*(z*B z))^2)
      (((4*c-2*w+t) * (w+1+(-1)*(1*B 1))^2 -
        ((w+1+(-1)*(1*B 1)) - 1*(-(B 1 + 1*B1 1))) *
          (((2:ℕ):ℝ) * (w+1+(-1)*(1*B 1))^(2-1) * (-(2*c)))) /
        ((w+1+(-1)*(1*B 1))^2)^2) 1 := hN.div hP hne
  refine hQ.congr_deriv ?_
  rw [hD1, h0, h1]
  norm_num
  ring

theorem key (f : Forest) :
    branchSum f 1 = width f ∧ B1 f 1 = 2*(count f:ℝ) - width f ∧
    (∀ᶠ z in 𝓝 (1:ℝ), HasDerivAt (branchSum f) (B1 f z) z) ∧
    HasDerivAt (B1 f) (T f) 1 := by
  induction f with
  | nil =>
    refine ⟨by simp [branchSum, width], by simp [B1, count, width], ?_, ?_⟩
    · exact Eventually.of_forall fun z => by
        simpa [branchSum, B1] using hasDerivAt_const z (0:ℝ)
    · simpa [B1, T] using hasDerivAt_const (1:ℝ) (0:ℝ)
  | cons k s ihk ihs =>
    obtain ⟨hk0, hk1, hkd, hkT⟩ := ihk
    obtain ⟨hs0, hs1, hsd, hsT⟩ := ihs
    have hkd1 : HasDerivAt (branchSum k) (B1 k 1) 1 := hkd.self_of_nhds
    have hD1 : (width k:ℝ)+1+(-1)*(1*branchSum k 1) = 1 := by rw [hk0]; ring
    have hcont : ContinuousAt (fun y => (width k:ℝ)+1+(-1)*(y*branchSum k y)) 1 :=
      (continuousAt_const.add (continuousAt_const.mul
        (continuousAt_id.mul hkd1.continuousAt)))
    have hne : ∀ᶠ z in 𝓝 (1:ℝ), (width k:ℝ)+1+(-1)*(z*branchSum k z) ≠ 0 :=
      hcont.eventually_ne (by rw [hD1]; norm_num)
    have hBeq : branchSum (.cons k s) = fun z =>
        z*((width k:ℝ)+1+(-1)*(z*branchSum k z))⁻¹+branchSum s z := rfl
    have hB1eq : B1 (.cons k s) = fun z =>
      (((width k:ℝ)+1+(-1)*(z*branchSum k z)) - z * (-(branchSum k z + z * B1 k z))) /
        ((width k:ℝ)+1+(-1)*(z*branchSum k z))^2 + B1 s z := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hBeq]; simp only []; rw [hD1, hs0]; simp [width]
    · rw [hB1eq]; simp only []; rw [hD1, hs1, hk0, hk1]; simp [width, count]; ring
    · filter_upwards [hkd, hsd, hne] with z hz hsz hnz
      rw [hBeq, hB1eq]
      exact (step1 _ _ _ _ hz hnz).add hsz
    · rw [hB1eq]
      have h2 := step2 (width k) (count k) (T k) (branchSum k) (B1 k)
        (by rw [← hk1]; exact hkd1) hkT hk0 hk1
      exact h2.add hsT

noncomputable def F (f : Forest) : ℝ := 6*(count f:ℝ) - 2*(width f:ℝ) + T f

lemma F_cons (k s : Forest) :
    F (.cons k s) = F k + F s + 8*(count k:ℝ)^2 + 8*(count k:ℝ) + 4 := by
  simp only [F, T, count, width]; push_cast; ring

lemma F_le (f : Forest) : F f ≤ (8*(count f:ℝ)^3+4*(count f:ℝ))/3 := by
  induction f with
  | nil => simp [F, T, count, width]
  | cons k s ihk ihs =>
    rw [F_cons]
    have ha : (0:ℝ) ≤ count k := Nat.cast_nonneg _
    have hb : (0:ℝ) ≤ count s := Nat.cast_nonneg _
    simp only [count]; push_cast
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg hb hb]

lemma count_path (n : ℕ) : count (path n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [path, count, ih]

lemma F_path (n : ℕ) : F (path n) = (8*(n:ℝ)^3+4*(n:ℝ))/3 := by
  induction n with
  | zero => simp [F, T, count, width, path]
  | succ n ih =>
    have : F (.nil) = 0 := by simp [F, T, count, width]
    rw [path, F_cons, ih, this, count_path]; push_cast; ring

lemma moment (f : Forest) (hw : 0 < width f) : (width f:ℝ) * secondMoment f = F f := by
  obtain ⟨h0, h1, hd, hT⟩ := key f
  have hw' : (width f:ℝ) ≠ 0 := by positivity
  have hG : ∀ᶠ z in 𝓝 (1:ℝ), HasDerivAt (returnGen f)
      ((1/(width f:ℝ))*(branchSum f z + z * B1 f z)) z := by
    filter_upwards [hd] with z hz
    have e1 : HasDerivAt (fun y => y * branchSum f y) (1 * branchSum f z + z * B1 f z) z :=
      (hasDerivAt_id' z).mul hz
    have := e1.const_mul (1/(width f:ℝ))
    have he : returnGen f = fun z => (1/(width f:ℝ))*(z*branchSum f z) := rfl
    rw [he]
    exact this.congr_deriv (by ring)
  have hEq : deriv (returnGen f) =ᶠ[𝓝 1]
      fun z => (1/(width f:ℝ))*(branchSum f z + z * B1 f z) := by
    filter_upwards [hG] with z hz using hz.deriv
  have hd1 : HasDerivAt (branchSum f) (B1 f 1) 1 := hd.self_of_nhds
  have e2 : HasDerivAt (fun y => y * B1 f y) (1 * B1 f 1 + 1 * T f) 1 :=
    (hasDerivAt_id' (1:ℝ)).mul hT
  have h2 : HasDerivAt (fun z => (1/(width f:ℝ))*(branchSum f z + z * B1 f z))
      ((1/(width f:ℝ))*(B1 f 1 + (1 * B1 f 1 + 1 * T f))) 1 :=
    (hd1.add e2).const_mul _
  have h3 : deriv (returnGen f) 1 = (1/(width f:ℝ))*(branchSum f 1 + 1 * B1 f 1) :=
    hEq.self_of_nhds
  unfold secondMoment
  rw [hEq.deriv_eq, h2.deriv, h3, h0, h1]
  unfold F
  field_simp
  ring

end OMA.P435603

theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  refine ⟨fun f hw => ?_, fun m hm => ?_⟩
  · rw [OMA.P435603.moment f hw]; exact OMA.P435603.F_le f
  · have hw : width (path m) = 1 := by
      cases m with
      | zero => omega
      | succ n => simp [path, width]
    have h := OMA.P435603.moment (path m) (by omega)
    rw [hw, OMA.P435603.F_path] at h
    simpa using h
