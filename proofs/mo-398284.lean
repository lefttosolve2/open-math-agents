import OMAStatements.S_mo_398284

open QuaternionAlgebra Polynomial

namespace OMA.Disp

abbrev H := QuaternionAlgebra ℚ (-1) 0 (-7)

def nrd (x : H) : ℚ := x.re^2 + x.imI^2 + 7*x.imJ^2 + 7*x.imK^2

lemma nrd_mul (x y : H) : nrd (x*y) = nrd x * nrd y := by
  simp [nrd]; ring

lemma nrd_eq_zero (x : H) (h : nrd x = 0) : x = 0 := by
  unfold nrd at h
  have h1 : x.re = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imI = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imJ = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h4 : x.imK = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  ext <;> simp [h1, h2, h3, h4]

instance : NoZeroDivisors H where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have := nrd_mul x y
    rw [h] at this
    have h0 : nrd (0:H) = 0 := by simp [nrd]
    rw [h0] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact Or.inl (nrd_eq_zero x h1)
    · exact Or.inr (nrd_eq_zero y h1)

instance : IsDomain H := NoZeroDivisors.to_isDomain _

def cj (x : H) : H := ⟨x.re, -x.imI, -x.imJ, -x.imK⟩

lemma am (q : ℚ) : algebraMap ℚ H q = ⟨q, 0, 0, 0⟩ := by ext <;> simp

lemma cj_mul (x : H) : cj x * x = algebraMap ℚ H (nrd x) := by
  rw [am]; ext <;> simp [cj, nrd] <;> ring

instance : IsSimpleRing H := by
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨inferInstance, fun I _ => ?_⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  rw [Ideal.eq_top_iff_one]
  have hn : nrd x ≠ 0 := fun h => hx0 (nrd_eq_zero x h)
  have : (algebraMap ℚ H (nrd x)⁻¹ * cj x) * x = 1 := by
    rw [mul_assoc, cj_mul, ← map_mul, inv_mul_cancel₀ hn, map_one]
  rw [← this]
  exact I.mul_mem_left _ hx

lemma center (a : H) (h : ∀ x : H, Commute a x) : ∃ q : ℚ, a = algebraMap ℚ H q := by
  have hi := (h ⟨0,1,0,0⟩).eq
  have hj := (h ⟨0,0,1,0⟩).eq
  have e1 := congrArg QuaternionAlgebra.imJ hi
  have e2 := congrArg QuaternionAlgebra.imK hi
  have e3 := congrArg QuaternionAlgebra.imI hj
  have e4 := congrArg QuaternionAlgebra.imK hj
  simp at e1 e2 e3 e4
  refine ⟨a.re, ?_⟩
  ext <;> simp <;> linarith


def mk (a b c d : ℤ) : H := ⟨a + c/2, b + d/2, c/2, d/2⟩

lemma mk_mul (a b c d a2 b2 c2 d2 : ℤ) : mk a b c d * mk a2 b2 c2 d2 =
    mk ((-2)*d*d2 + (-1)*d*b2 + (-2)*c*c2 + (-1)*b*b2 + a*a2)
       ((-2)*d*c2 + 2*c*d2 + c*b2 + b*a2 + a*b2)
       (d*b2 + c*c2 + c*a2 + (-1)*b*d2 + a*c2)
       (d*c2 + d*a2 + (-1)*c*b2 + b*c2 + a*d2) := by
  ext <;> simp [mk] <;> ring

lemma mk_add (a b c d a2 b2 c2 d2 : ℤ) : mk a b c d + mk a2 b2 c2 d2 =
    mk (a+a2) (b+b2) (c+c2) (d+d2) := by
  ext <;> simp [mk] <;> ring

def O : Subalgebra ℤ H where
  carrier := {x | ∃ a b c d : ℤ, x = mk a b c d}
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a2, b2, c2, d2, rfl⟩
    exact ⟨_, _, _, _, mk_mul a b c d a2 b2 c2 d2⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a2, b2, c2, d2, rfl⟩
    exact ⟨_, _, _, _, mk_add a b c d a2 b2 c2 d2⟩
  algebraMap_mem' r := ⟨r, 0, 0, 0, by ext <;> simp [mk]⟩

lemma mem_O {x : H} : x ∈ O ↔ ∃ a b c d : ℤ, x = mk a b c d := Iff.rfl

def cA (x : H) : ℤ := (x.re - x.imJ).num
def cB (x : H) : ℤ := (x.imI - x.imK).num
def cC (x : H) : ℤ := (2*x.imJ).num
def cD (x : H) : ℤ := (2*x.imK).num

@[simp] lemma cA_mk (a b c d : ℤ) : cA (mk a b c d) = a := by
  have : (mk a b c d).re - (mk a b c d).imJ = (a:ℚ) := by simp [mk]
  rw [cA, this, Rat.num_intCast]
@[simp] lemma cB_mk (a b c d : ℤ) : cB (mk a b c d) = b := by
  have : (mk a b c d).imI - (mk a b c d).imK = (b:ℚ) := by simp [mk]
  rw [cB, this, Rat.num_intCast]
@[simp] lemma cC_mk (a b c d : ℤ) : cC (mk a b c d) = c := by
  have : 2 * (mk a b c d).imJ = (c:ℚ) := by simp [mk]; ring
  rw [cC, this, Rat.num_intCast]
@[simp] lemma cD_mk (a b c d : ℤ) : cD (mk a b c d) = d := by
  have : 2 * (mk a b c d).imK = (d:ℚ) := by simp [mk]; ring
  rw [cD, this, Rat.num_intCast]

lemma eq_mk_of_mem {x : H} (hx : x ∈ O) : x = mk (cA x) (cB x) (cC x) (cD x) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  simp

def emb : (Fin 4 → ℤ) →ₗ[ℤ] O where
  toFun v := ⟨mk (v 0) (v 1) (v 2) (v 3), _, _, _, _, rfl⟩
  map_add' v w := by
    apply Subtype.ext; simp only [Subalgebra.coe_add, mk_add]; rfl
  map_smul' r v := by
    apply Subtype.ext
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul]
    ext <;> simp [mk] <;> ring

lemma emb_surj : Function.Surjective emb := by
  rintro ⟨x, a, b, c, d, rfl⟩
  exact ⟨![a, b, c, d], rfl⟩


open OMA.S_mo_398284 in
lemma O_full : IsFullOrder O := by
  refine ⟨Module.Finite.of_surjective emb emb_surj, ?_⟩
  rw [Submodule.eq_top_iff']
  intro x
  have h1 : (1:H) ∈ O := O.one_mem
  have hi : mk 0 1 0 0 ∈ O := ⟨_, _, _, _, rfl⟩
  have hj : mk (-1) 0 2 0 ∈ O := ⟨_, _, _, _, rfl⟩
  have hk : mk 0 (-1) 0 2 ∈ O := ⟨_, _, _, _, rfl⟩
  have : x = x.re • (1:H) + x.imI • mk 0 1 0 0 + x.imJ • mk (-1) 0 2 0 + x.imK • mk 0 (-1) 0 2 := by
    ext <;> simp [mk]
  rw [this]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by assumption))

noncomputable def fpol (y : H) : ℚ[X] := X^2 - C (2*y.re) * X + C (nrd y)

lemma fpol_monic (y : H) : (fpol y).Monic := by
  unfold fpol
  monicity!

lemma fpol_natDegree (y : H) : (fpol y).natDegree = 2 := by
  unfold fpol
  compute_degree!

lemma fpol_aeval (y : H) : aeval y (fpol y) = 0 := by
  unfold fpol
  simp only [map_sub, map_add, map_mul, aeval_X, aeval_C, map_pow]
  rw [am, am]
  ext <;> simp [nrd, pow_two] <;> ring

lemma integral_coeffs (y : H) (hy : IsIntegral ℤ y) :
    ∃ n m : ℤ, 2 * y.re = n ∧ nrd y = m := by
  obtain ⟨P, hPm, hP⟩ := hy
  have hPy : aeval y (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]; exact hP
  have hd0 : minpoly ℚ y ∣ P.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ y hPy
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hPm hd0
  have hyQ : IsIntegral ℚ y := IsIntegral.of_finite ℚ y
  rw [(minpoly.monic hyQ).leadingCoeff, map_one, mul_one] at hg
  by_cases hr : y ∈ (algebraMap ℚ H).range
  · obtain ⟨q, rfl⟩ := hr
    have h1 : minpoly ℚ (algebraMap ℚ H q) = X - C q := minpoly.eq_X_sub_C H q
    rw [h1] at hg
    have hc := congrArg (fun f => Polynomial.coeff f 0) hg
    simp at hc
    obtain ⟨n, hn⟩ : ∃ n : ℤ, q = n := ⟨-(g.coeff 0), by push_cast; linarith⟩
    refine ⟨2*n, n^2, ?_, ?_⟩
    · rw [am]; simp [hn]
    · rw [am]; simp [nrd, hn]
  · have h2 : 2 ≤ (minpoly ℚ y).natDegree := (minpoly.two_le_natDegree_iff hyQ).mpr hr
    have hd : minpoly ℚ y ∣ fpol y := minpoly.dvd ℚ y (fpol_aeval y)
    have heq : fpol y = minpoly ℚ y :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyQ) (fpol_monic y) hd
        (by rw [fpol_natDegree]; exact h2)
    rw [← heq] at hg
    have hc0 := congrArg (fun f => Polynomial.coeff f 0) hg
    have hc1 := congrArg (fun f => Polynomial.coeff f 1) hg
    simp [fpol] at hc0 hc1
    exact ⟨-(g.coeff 1), g.coeff 0, by push_cast; linarith, by linarith⟩

lemma seven (W Z : ℤ) (h : (7:ℤ) ∣ W^2+Z^2) : (7:ℤ) ∣ W ∧ (7:ℤ) ∣ Z := by
  have key : ∀ a b : ZMod 7, a^2+b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (W^2+Z^2) 7).mpr (by exact_mod_cast h)
  push_cast at h'
  obtain ⟨h1, h2⟩ := key _ _ h'
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd W 7).mp h1,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd Z 7).mp h2⟩

open OMA.S_mo_398284 in
lemma O_max : IsMaxOrder O := by
  refine ⟨O_full, fun O' hO' hle => le_antisymm ?_ hle⟩
  intro x hx
  have := hO'.1
  have hint : ∀ y ∈ O', IsIntegral ℤ y := by
    intro y hy
    have := IsIntegral.of_finite ℤ (⟨y, hy⟩ : O')
    exact this.map O'.val
  have hi : mk 0 1 0 0 ∈ O' := hle ⟨_, _, _, _, rfl⟩
  have he2 : mk 0 0 1 0 ∈ O' := hle ⟨_, _, _, _, rfl⟩
  have he3 : mk 0 0 0 1 ∈ O' := hle ⟨_, _, _, _, rfl⟩
  obtain ⟨n0, m, h0, hm⟩ := integral_coeffs x (hint x hx)
  obtain ⟨n1, -, h1, -⟩ := integral_coeffs _ (hint _ (O'.mul_mem hx hi))
  obtain ⟨n2, -, h2, -⟩ := integral_coeffs _ (hint _ (O'.mul_mem hx he2))
  obtain ⟨n3, -, h3, -⟩ := integral_coeffs _ (hint _ (O'.mul_mem hx he3))
  simp [mk] at h1 h2 h3
  unfold nrd at hm
  have hW : ((n0 - 2*n2 : ℤ) : ℚ) = 14 * x.imJ := by push_cast; linarith
  have hZ : ((n1 - 2*n3 : ℤ) : ℚ) = 14 * x.imK := by push_cast; linarith
  have h28 : 28 * m = 7*n0^2 + 7*n1^2 + (n0 - 2*n2)^2 + (n1 - 2*n3)^2 := by
    have : (28 * m : ℚ) = 7*n0^2 + 7*n1^2 + ((n0 - 2*n2 : ℤ) : ℚ)^2 + ((n1 - 2*n3 : ℤ):ℚ)^2 := by
      rw [hW, hZ, ← hm, ← h0]
      have : (n1:ℚ) = -2 * x.imI := by linarith
      rw [this]; ring
    exact_mod_cast this
  have h7 : (7:ℤ) ∣ (n0 - 2*n2)^2 + (n1 - 2*n3)^2 := ⟨4*m - n0^2 - n1^2, by linarith⟩
  obtain ⟨⟨w, hw⟩, ⟨z, hz⟩⟩ := seven _ _ h7
  have hw' : (n0 : ℚ) - 2 * n2 = 7 * w := by exact_mod_cast hw
  have hz' : (n1 : ℚ) - 2 * n3 = 7 * z := by exact_mod_cast hz
  refine ⟨3*w + n2, -(4*z + n3), w, z, ?_⟩
  ext <;> simp [mk] <;> push_cast at hW hZ ⊢ <;> linarith

lemma one_eq : (1:H) = mk 1 0 0 0 := by ext <;> simp [mk]

lemma nrd_mk (a b c d : ℤ) : nrd (mk a b c d) = ((a^2+a*c+2*c^2+b^2+b*d+2*d^2 : ℤ) : ℚ) := by
  simp [nrd, mk]; ring

lemma unit_cd (u : Oˣ) : cC (u:O) = 0 ∧ cD (u:O) = 0 := by
  obtain ⟨a, b, c, d, hx⟩ := (u:O).2
  obtain ⟨a2, b2, c2, d2, hy⟩ := ((u⁻¹ : Oˣ):O).2
  have h1 : ((u:O):H) * ((u⁻¹ : Oˣ):O) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
  have h2 := congrArg nrd h1
  rw [nrd_mul, hx, hy, nrd_mk, nrd_mk] at h2
  have h3 : nrd (1:H) = 1 := by simp [nrd]
  rw [h3] at h2
  have h4 : (a^2+a*c+2*c^2+b^2+b*d+2*d^2) * (a2^2+a2*c2+2*c2^2+b2^2+b2*d2+2*d2^2) = 1 := by
    exact_mod_cast h2
  have hn1 : 0 ≤ a^2+a*c+2*c^2+b^2+b*d+2*d^2 := by
    nlinarith [sq_nonneg (2*a+c), sq_nonneg c, sq_nonneg (2*b+d), sq_nonneg d]
  have hn2 : 0 ≤ a2^2+a2*c2+2*c2^2+b2^2+b2*d2+2*d2^2 := by
    nlinarith [sq_nonneg (2*a2+c2), sq_nonneg c2, sq_nonneg (2*b2+d2), sq_nonneg d2]
  have h5 : a^2+a*c+2*c^2+b^2+b*d+2*d^2 = 1 := Int.eq_one_of_mul_eq_one_right hn1 h4
  have hc : c^2 < 1 := by nlinarith [sq_nonneg (2*a+c), sq_nonneg c, sq_nonneg (2*b+d), sq_nonneg d]
  have hd : d^2 < 1 := by nlinarith [sq_nonneg (2*a+c), sq_nonneg c, sq_nonneg (2*b+d), sq_nonneg d]
  have hc0 : c = 0 := by
    have : -1 < c ∧ c < 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hd0 : d = 0 := by
    have : -1 < d ∧ d < 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rw [hx]; simp [hc0, hd0]

def Mat (p : ℕ) (s : ZMod p) (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(a:ZMod p) + s*(b+d), -2*c + s*(b-d); (c:ZMod p) - s*d, a + c - s*(b+d)]

def rho (p : ℕ) (s : ZMod p) (hs : s*s = -1) : O →+* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun x := Mat p s (cA x) (cB x) (cC x) (cD x)
  map_one' := by
    show Mat p s (cA (1:H)) (cB (1:H)) (cC (1:H)) (cD (1:H)) = 1
    rw [one_eq]; simp only [cA_mk, cB_mk, cC_mk, cD_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mat]
  map_zero' := by
    show Mat p s (cA (0:H)) (cB (0:H)) (cC (0:H)) (cD (0:H)) = 0
    have : (0:H) = mk 0 0 0 0 := by ext <;> simp [mk]
    rw [this]; simp only [cA_mk, cB_mk, cC_mk, cD_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mat]
  map_add' x y := by
    obtain ⟨a, b, c, d, hx⟩ := x.2
    obtain ⟨a2, b2, c2, d2, hy⟩ := y.2
    simp only [Subalgebra.coe_add, hx, hy, mk_add, cA_mk, cB_mk, cC_mk, cD_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mat] <;> ring
  map_mul' x y := by
    obtain ⟨a, b, c, d, hx⟩ := x.2
    obtain ⟨a2, b2, c2, d2, hy⟩ := y.2
    simp only [Subalgebra.coe_mul, hx, hy, mk_mul, cA_mk, cB_mk, cC_mk, cD_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-((b+d)*(b2+d2) + (b-d)*(-d2) : ZMod p)) * hs
    · linear_combination (-((b+d)*(b2-d2) - (b-d)*(b2+d2) : ZMod p)) * hs
    · linear_combination (-(-d*(b2+d2) + (b+d)*d2 : ZMod p)) * hs
    · linear_combination (-(-d*(b2-d2) + (b+d)*(b2+d2) : ZMod p)) * hs

lemma rho_mk (p : ℕ) (s : ZMod p) (hs : s*s = -1) (a b c d : ℤ) (h : mk a b c d ∈ O) :
    rho p s hs ⟨mk a b c d, h⟩ = Mat p s a b c d := by
  show Mat p s (cA (mk a b c d)) (cB (mk a b c d)) (cC (mk a b c d)) (cD (mk a b c d)) = _
  simp

lemma rho_surj (p : ℕ) [Fact p.Prime] (s : ZMod p) (hs : s*s = -1) (hp7 : (7 : ZMod p) ≠ 0) :
    Function.Surjective (rho p s hs) := by
  intro M
  set t : ZMod p := (7 : ZMod p)⁻¹ with ht_def
  have ht : 7 * t = 1 := mul_inv_cancel₀ hp7
  refine ⟨⟨mk ((M 0 0 - (M 0 1 + 2*M 1 0 + 3*(t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1))) - (t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1)))).valMinAbs ((-s*(M 0 1 + 2*M 1 0 + 3*(t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1))))).valMinAbs ((M 1 0 + (t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1)))).valMinAbs ((-s*(t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1)))).valMinAbs, mem_O.mpr ⟨_, _, _, _, rfl⟩⟩, ?_⟩
  rw [rho_mk]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mat, ZMod.coe_valMinAbs]
  · linear_combination (-((M 0 1 + 2*M 1 0 + 3*(t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1))) + (t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1)))) * hs
  · linear_combination (-((M 0 1 + 2*M 1 0 + 3*(t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1))) - (t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1)))) * hs
  · linear_combination ((t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1))) * hs
  · linear_combination ((M 0 1 + 2*M 1 0 + 3*(t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1))) + (t*(M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1))) * hs - (M 0 0 - M 1 1 - 3*M 1 0 - 2*M 0 1) * ht

lemma rho_ker (p : ℕ) [Fact p.Prime] (s : ZMod p) (hs : s*s = -1) (hp7 : (7 : ZMod p) ≠ 0)
    (x : O) : rho p s hs x = 0 ↔ ∃ y : O, x = (p : O) * y := by
  constructor
  · intro h
    obtain ⟨a, b, c, d, hx⟩ := x.2
    have hx' : x = ⟨mk a b c d, mem_O.mpr ⟨_, _, _, _, rfl⟩⟩ := Subtype.ext hx
    rw [hx', rho_mk] at h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    simp [Mat] at e00 e01 e10 e11
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have h7 : 7 * s * (d : ZMod p) = 0 := by linear_combination e00 - e11 - 2*e01 - 3*e10
    have hd : (d : ZMod p) = 0 := by
      rcases mul_eq_zero.mp h7 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hp7
        · exact absurd h hs0
      · exact h
    have hc : (c : ZMod p) = 0 := by linear_combination e10 + s * hd
    have hsb : s * (b : ZMod p) = 0 := by linear_combination e01 + 2*e10 + 3 * s * hd
    have hb : (b : ZMod p) = 0 := by
      rcases mul_eq_zero.mp hsb with h | h
      · exact absurd h hs0
      · exact h
    have ha : (a : ZMod p) = 0 := by linear_combination e00 - s * hb - s * hd
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc
    obtain ⟨d', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
    refine ⟨⟨mk a' b' c' d', _, _, _, _, rfl⟩, ?_⟩
    apply Subtype.ext
    rw [hx]
    simp only [Subalgebra.coe_mul]
    have : ((p : O) : H) = (p : H) := rfl
    rw [this]
    ext <;> simp [mk] <;> ring
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

end OMA.Disp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398284.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 2 le_rfl OMA.Disp.H OMA.Disp.center
    (by rw [QuaternionAlgebra.finrank_eq_four]; norm_num) OMA.Disp.O OMA.Disp.O_max
  obtain ⟨p, hp, hNp, hmod⟩ := Nat.exists_prime_gt_modEq_one (max N 7) (by norm_num : (4:ℕ) ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 ≠ 3 := by
    have := hmod; unfold Nat.ModEq at this; omega
  obtain ⟨s, hs⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hp4
  have hs' : s * s = -1 := hs.symm
  have hp7 : (7 : ZMod p) ≠ 0 := by
    intro h7
    have : ((7:ℕ) : ZMod p) = 0 := by exact_mod_cast h7
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := le_max_right N 7
    omega
  obtain ⟨u, i, j, hij, hne⟩ := hN p hp (lt_of_le_of_lt (le_max_left _ _) hNp)
    (OMA.Disp.rho p s hs') ⟨OMA.Disp.rho_surj p s hs' hp7, OMA.Disp.rho_ker p s hs' hp7⟩
  obtain ⟨hc, hd⟩ := OMA.Disp.unit_cd u
  apply hne
  fin_cases i <;> fin_cases j <;> simp at hij
  show OMA.Disp.Mat p s _ _ (OMA.Disp.cC (u : OMA.Disp.O)) (OMA.Disp.cD (u : OMA.Disp.O)) 1 0 = 0
  rw [hc, hd]
  simp [OMA.Disp.Mat]
