import OMAStatements.S_mo_304077
import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

open OMA.S_mo_304077

namespace OMA.P_mo_304077

lemma geom_id (d m : ℕ) : geomSum (1+d) m * d + 1 = (1+d)^m := by
  induction m with
  | zero => simp [geomSum]
  | succ m ih =>
    rw [geomSum, add_mul, pow_succ, ← ih]
    ring

lemma lte (p e n u : ℕ) (hp : p.Prime) (he : 1 ≤ e) (he2 : p = 2 → 2 ≤ e)
    (hu : ¬ p ∣ u) :
    ∃ t, geomSum (1+u*p^e) (p^n) = p^n*t ∧ t.Coprime p := by
  letI : Fact p.Prime := ⟨hp⟩
  let d := u*p^e
  let g := geomSum (1+d) (p^n)
  have hu0 : u ≠ 0 := by intro h; subst u; exact hu (dvd_zero _)
  have hd0 : d ≠ 0 := mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  have hpd : p ∣ d := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : e ≠ 0)) _
  have hpx : ¬ p ∣ 1+d := by
    intro h
    have : p ∣ 1 := by simpa using Nat.dvd_sub h hpd
    exact hp.not_dvd_one this
  have hmul : (1+d)^(p^n)-1 = g*d := by
    have h : g*d+1 = (1+d)^(p^n) := geom_id d (p^n)
    rw [← h, Nat.add_sub_cancel]
  have hg0 : g ≠ 0 := by
    have h := Nat.pow_lt_pow_left (by omega : 1 < 1+d) (pow_ne_zero n hp.ne_zero)
    simp only [one_pow] at h
    intro hg
    rw [hg, zero_mul] at hmul
    omega
  have hval : padicValNat p (g*d) = padicValNat p d + n := by
    rw [← hmul]
    by_cases h2 : p = 2
    · subst p
      have hd4 : 4 ∣ d := dvd_mul_of_dvd_right (by
        exact pow_dvd_pow 2 (he2 rfl)) _
      have h := Int.two_pow_two_pow_sub_pow_two_pow (x := (1+d : ℕ)) (y := 1) n
        (by simpa using (show (4 : ℤ) ∣ (d : ℤ) from by exact_mod_cast hd4))
        (by exact_mod_cast hpx)
      simp only [one_pow, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at h
      have hh : ((1+d)^(2^n)-1 : ℕ) ≠ 0 := by rw [hmul]; exact mul_ne_zero hg0 hd0
      rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, padicValNat_eq_emultiplicity hh,
        padicValNat_eq_emultiplicity hd0, ← Int.natCast_emultiplicity,
        ← Int.natCast_emultiplicity, Int.natCast_sub (one_le_pow₀ (by omega : 1 ≤ 1+d))]
      push_cast
      simpa using h
    · have hh := padicValNat.pow_sub_pow (hp.odd_of_ne_two h2) (by omega : 1 < 1+d)
        (by simpa using hpd) hpx (pow_ne_zero n hp.ne_zero)
      simpa [padicValNat.prime_pow] using hh
  have hvg : padicValNat p g = n := by
    rw [padicValNat.mul hg0 hd0] at hval
    omega
  obtain ⟨t, ht⟩ := (padicValNat_dvd_iff_le hg0).2 (show n ≤ padicValNat p g by omega)
  refine ⟨t, ht, (hp.coprime_iff_not_dvd.2 ?_).symm⟩
  rintro ⟨k, hk⟩
  have hbad : p^(n+1) ∣ g := ⟨k, by rw [ht, hk, pow_succ, mul_assoc]⟩
  have := (padicValNat_dvd_iff_le hg0).1 hbad
  omega

section Groups
variable {G H : Type*} [CommGroup G] [CommGroup H]

lemma iter_succ (σ : G →* G) (m : ℕ) (x : G) :
    iterHom σ (m+1) x = σ (iterHom σ m x) := rfl

lemma iter_zero (σ : G →* G) (x : G) : iterHom σ 0 x = x := rfl

lemma iter_comm (σ : G →* G) (m : ℕ) (x : G) :
    iterHom σ m (σ x) = σ (iterHom σ m x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iter_succ, ih]

lemma iter_eq_pow (σ : G →* G) (q : ℕ) (x : G) (hx : σ x = x^q) (m : ℕ) :
    iterHom σ m x = x^(q^m) := by
  induction m with
  | zero => simp [iter_zero]
  | succ m ih => rw [iter_succ, ih, map_pow, hx, ← pow_mul, pow_succ']

lemma norm_eq_pow (σ : G →* G) (q : ℕ) (x : G) (hx : σ x = x^q) (m : ℕ) :
    normOp σ m x = x^(geomSum q m) := by
  induction m with
  | zero => simp [normOp, geomSum]
  | succ m ih => rw [normOp, ih, iter_eq_pow σ q x hx, geomSum, pow_add]

lemma norm_fixed (σ : G →* G) (x : G) (hx : σ x = x) (m : ℕ) :
    normOp σ m x = x^m := by
  have hi : ∀ j, iterHom σ j x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [iter_succ, ih, hx]
  induction m with
  | zero => simp [normOp]
  | succ m ih => rw [normOp, ih, hi, pow_succ]

def normH (σ : G →* G) (m : ℕ) : G →* G where
  toFun := normOp σ m
  map_one' := by induction m with
    | zero => rfl
    | succ m ih => simp [normOp, ih]
  map_mul' x y := by induction m with
    | zero => simp [normOp]
    | succ m ih => simp [normOp, ih, mul_mul_mul_comm]

lemma norm_transport (σ : G →* G) (τ : H →* H) (pr : G →* H)
    (hc : ∀ x, pr (σ x) = τ (pr x)) (m : ℕ) (x : G) :
    pr (normOp σ m x) = normOp τ m (pr x) := by
  have hi : ∀ j, pr (iterHom σ j x) = iterHom τ j (pr x) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [iter_succ, iter_succ, hc, ih]
  induction m with
  | zero => simp [normOp]
  | succ m ih => simp only [normOp, map_mul, ih, hi]

lemma norm_shift (σ : G →* G) (m : ℕ) (x : G) :
    normOp σ m (σ x) * x = normOp σ m x * iterHom σ m x := by
  induction m with
  | zero => simp [normOp, iter_zero]
  | succ m ih =>
    simp only [normOp, iter_comm, iter_succ]
    rw [← mul_right_comm, ih]

lemma root_solve (x : G) (b c : ℕ) (h : x^c = 1) (hc : b.Coprime c) :
    ∃ m : ℕ, (x^b)^m = x := by
  exact exists_pow_eq_self_of_coprime (hc.of_dvd_right (orderOf_dvd_of_pow_eq_one h))

lemma power_norm (σ : G →* G) (p e n u : ℕ) (ζ : G)
    (hp : p.Prime) (he : 1 ≤ e) (he2 : p=2 → 2 ≤ e) (hu : ¬ p ∣ u)
    (hz : ζ^(p^(e+n)) = 1) (hs : σ ζ = ζ^(1+u*p^e)) (r : ℕ) :
    ∃ m, normOp σ (p^n) (ζ^m) = (ζ^(p^n))^r := by
  obtain ⟨t, ht, hc⟩ := lte p e n u hp he he2 hu
  have hh : (ζ^(p^n))^(p^e) = 1 := by rw [← pow_mul, ← pow_add, add_comm]; exact hz
  obtain ⟨k, hk⟩ := root_solve _ _ _ hh (hc.pow_right e)
  refine ⟨k*r, ?_⟩
  change normH σ (p^n) (ζ^(k*r)) = _
  rw [map_pow]
  change normOp σ (p^n) ζ ^ (k*r) = _
  rw [norm_eq_pow σ _ ζ hs, ht, pow_mul, pow_mul, hk]

lemma fixed_norm (σ : G →* G) (p n s : ℕ) (a : G)
    (hc : p.Coprime s) (ha : σ a = a) (hs : a^s=1) :
    ∃ m, normOp σ (p^n) (a^m) = a := by
  obtain ⟨m, hm⟩ := root_solve _ _ _ hs (hc.pow_left n)
  exact ⟨m, by rw [norm_fixed σ _ (by rw [map_pow, ha]), ← pow_mul, mul_comm m, pow_mul, hm]⟩

lemma full_norm (σ : G →* G) (p e n u s : ℕ) (ζ a : G)
    (hp : p.Prime) (he : 1 ≤ e) (he2 : p=2 → 2 ≤ e) (hu : ¬ p ∣ u)
    (hc : p.Coprime s) (hz : ζ^(p^(e+n))=1) (hs : σ ζ=ζ^(1+u*p^e))
    (ha : σ a=a) (haorder : a^(s*p^e)=1)
    (hy : ∀ k : ℕ, let y := a * ((a^(p^e))^(p^n*k))⁻¹;
      σ y=y → y^(p^e)=1 → ∃ r, y=(ζ^(p^n))^r) :
    ∃ m₁ m₂, normOp σ (p^n) (a^(p^e*m₁)*ζ^m₂)=a := by
  let c := a^(p^e)
  have hcs : c^s=1 := by dsimp [c]; rw [← pow_mul, mul_comm]; exact haorder
  have hcc : σ c=c := by simp [c, ha]
  obtain ⟨k, hk⟩ := root_solve c _ _ hcs (hc.pow_left (e+n))
  let z := a * (c^(p^n*k))⁻¹
  have hzf : σ z=z := by simp [z, ha, hcc]
  have hzp : z^(p^e)=1 := by
    dsimp [z]
    rw [mul_pow, inv_pow, ← pow_mul]
    change c * (c^((p^n*k)*p^e))⁻¹ = 1
    rw [show (p^n*k)*p^e=p^(e+n)*k by rw [pow_add]; ring, pow_mul, hk, mul_inv_cancel]
  obtain ⟨r, hr⟩ := hy k hzf hzp
  obtain ⟨m, hm⟩ := power_norm σ p e n u ζ hp he he2 hu hz hs r
  refine ⟨k, m, ?_⟩
  change normH σ (p^n) (a^(p^e*k)*ζ^m)=a
  rw [map_mul]
  change normOp σ (p^n) (a^(p^e*k))*normOp σ (p^n) (ζ^m)=a
  rw [hm, ← hr, norm_fixed σ _ (by simp [ha]), pow_mul, ← pow_mul, mul_comm k, show a^(p^e) = c from rfl]
  simp [mul_assoc, mul_left_comm, mul_comm]

end Groups

lemma partOne : Part1 := by
  refine ⟨lte, power_norm, ?_, ?_⟩
  · intro G _ σ p n s a hc _ ha hs
    exact fixed_norm σ p n s a hc ha hs
  · intro G _ σ p e n u s ζ a hp he he2 hu hc _ hz hs ha hao hy
    exact full_norm σ p e n u s ζ a hp he he2 hu hc hz hs ha hao (fun k => hy _)

lemma partTwo : Part2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ σ J hj hc x
    rw [hc, hj]
  · intro G _ σ J hj hc hh x
    simpa [hc, hj] using hh x
  · intro G _ σ J p n x hp h2 hn hj hc hi hx h
    have hsq : ∀ y, σ (σ y)=y := fun y => by simpa [hc, hj] using h y
    obtain ⟨k, hk⟩ := (hp.odd_of_ne_two h2).pow (n := n)
    have hh : ∀ k : ℕ, iterHom σ (2*k+1) x = σ x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, iter_succ, iter_succ, hsq, ih]
    apply hx
    rw [← hh k, ← hk]
    exact hi x

lemma partThree : Part3 := by
  intro K I _ _ pr σK JK σI JI p e n u s ζ hp he he2 hu hc hs
    hperK hjK hcommK hperI hjI hcommI hprS hprJ hpζ hz hσζ ht hy h90 a α ha
  dsimp
  let β := α * (JK α)⁻¹
  let b := a * (JI a)⁻¹
  let m := p^n
  let N := normH σK m
  let M := normH σI m
  change σI b*b⁻¹ = pr β ∧ pr (N β)=1 ∧ σK (N β)=N β ∧
    N β * JK (N β)=1 ∧ _
  have hb : σI b*b⁻¹ = pr β := by
    dsimp [b, β]
    simp only [map_mul, map_inv, hprJ, ← ha, hcommI, mul_inv_rev, inv_inv]
    simp [mul_assoc, mul_left_comm, mul_comm, pow_two]
  have hprN : pr (N β)=1 := by
    change pr (normOp σK m β)=1
    rw [norm_transport σK σI pr hprS, ← hb]
    change M (σI b*b⁻¹)=1
    rw [map_mul, map_inv]
    have h := norm_shift σI m b
    rw [hperI] at h
    have hm : M (σI b) = M b := mul_right_cancel h
    rw [hm, mul_inv_cancel]
  have hfix : σK (N β)=N β := by
    have h := norm_shift σK m β
    rw [hperK] at h
    exact (norm_transport σK σK σK (fun _ => rfl) m β).trans (mul_right_cancel h)
  have hJ : JK (N β) = (N β)⁻¹ := by
    change JK (normOp σK m β) = _
    rw [norm_transport σK σK JK hcommK]
    have h : JK β=β⁻¹ := by dsimp [β]; simp [hjK, mul_inv_rev]
    rw [h]
    exact map_inv N β
  have hminus : N β * JK (N β)=1 := by rw [hJ, mul_inv_cancel]
  obtain ⟨k, l, hkl⟩ := full_norm σK p e n u s ζ (N β) hp he he2 hu hc hz hσζ
    hfix (ht _ hprN hfix hminus) (fun k hyfix hyorder => by
      apply hy _ _ hyfix hyorder
      simp [hprN])
  let w := (N β)^(p^e*k)*ζ^l
  have hw : pr w=1 := by simp [w, hprN, hpζ]
  have hNw : N w=N β := hkl
  have hN : N (β*w⁻¹)=1 := by rw [map_mul, map_inv, hNw, mul_inv_cancel]
  obtain ⟨γ, hγ⟩ := h90 _ hN
  have hβ : β=w*(σK γ*γ⁻¹) := by
    rw [← hγ]
    simp [mul_assoc, mul_left_comm, mul_comm, pow_two]
  have hbγ : σI b*b⁻¹=σI (pr γ)*(pr γ)⁻¹ := by
    rw [hb, hβ, map_mul, hw, one_mul, map_mul, hprS, map_inv]
  refine ⟨hb, hprN, hfix, hminus, w, γ, hw, hNw, hβ, hbγ, ?_⟩
  rw [map_mul, map_inv]
  calc
    σI b * (σI (pr γ))⁻¹ = (σI b*b⁻¹) * (σI (pr γ)*(pr γ)⁻¹)⁻¹ * (b*(pr γ)⁻¹) := by simp [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by rw [hbγ, mul_inv_cancel, one_mul]

lemma partFour : Part4 := by
  refine ⟨?_, ?_⟩
  · intro K I _ _ pr σ J a α δ ha hd
    dsimp
    rw [← ha, ← hd]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
    simp [mul_assoc, mul_left_comm, mul_comm, pow_two]
  · intro K I _ _ pr JK σ J a α δ hc hj ha hd
    constructor
    · simp only [← hd, map_mul, hj, ← ha, map_inv, hc, mul_inv_rev]
      simp [mul_assoc, mul_left_comm, mul_comm, pow_two]
    · simp only [← hd, map_mul, map_inv, hj, ← ha, hc, mul_inv_rev, inv_inv]
      simp [mul_assoc, mul_left_comm, mul_comm, pow_two]

end OMA.P_mo_304077

open OMA.P_mo_304077

theorem OMA.solution : type_of% @OMA.S_mo_304077.main :=
  ⟨partOne, partTwo, partThree, partFour⟩
