import OMAStatements.S_mo_304077
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace OMA.S_mo_304077.Proof

private lemma geom_add (q a b : ℕ) :
    geomSum q (a + b) = geomSum q a + q ^ a * geomSum q b := by
  induction b with
  | zero => simp [geomSum]
  | succ b ih =>
    change geomSum q (Nat.succ (a + b)) = geomSum q a + q ^ a * geomSum q (Nat.succ b)
    rw [geomSum, ih, geomSum, pow_add]
    ring

private lemma geom_mul (q a b : ℕ) :
    geomSum q (a * b) = geomSum q a * geomSum (q ^ a) b := by
  induction b with
  | zero => simp [geomSum]
  | succ b ih =>
    simp only [Nat.mul_succ, geom_add, geomSum, ih, pow_mul]
    ring

private def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + k

private lemma tri_formula (k : ℕ) : 2 * tri k + k = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tri]
    calc
      _ = (2 * tri k + k) + 2 * k + 1 := by ring
      _ = _ := by rw [ih]; ring

private lemma pow_linear (x p j : ℕ) (hx : p ∣ x) :
    (1 + x) ^ j ≡ 1 + j * x [MOD p ^ 2] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    have hd : p ^ 2 ∣ j * x ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) j
    have heq : (1 + j * x) * (1 + x) = 1 + (j + 1) * x + j * x ^ 2 := by ring
    rw [pow_succ]
    refine (ih.mul_right (1 + x)).trans ?_
    rw [heq]
    simpa using (Nat.ModEq.refl (1 + (j + 1) * x)).add
      (Nat.modEq_zero_iff_dvd.mpr hd)

private lemma geom_linear (x p k : ℕ) (hx : p ∣ x) :
    geomSum (1 + x) k ≡ k + tri k * x [MOD p ^ 2] := by
  induction k with
  | zero => simp [geomSum, tri, Nat.ModEq]
  | succ k ih =>
    have h := ih.add (pow_linear x p k hx)
    have heq : k + tri k * x + (1 + k * x) = k + 1 + (tri k + k) * x := by ring
    simpa only [geomSum, tri, heq] using h

private lemma geom_prime {p x : ℕ} (hp : Nat.Prime p)
    (hx : p ∣ x) (hx₂ : p = 2 → 4 ∣ x) :
    ∃ t : ℕ, geomSum (1 + x) p = p * t ∧ Nat.Coprime t p := by
  have hd : p ^ 2 ∣ tri p * x := by
    by_cases h : p = 2
    · subst p
      exact dvd_mul_of_dvd_right (hx₂ rfl) (tri 2)
    · have h₂ : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hdiv =>
        h ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hp.ne_one)
      have ht : p ∣ 2 * tri p := by
        have hsub : 2 * tri p = p ^ 2 - p := by
          have := tri_formula p
          omega
        rw [hsub]
        exact Nat.dvd_sub (dvd_pow_self p (by decide)) dvd_rfl
      obtain ⟨a, ha⟩ := h₂.dvd_of_dvd_mul_left ht
      obtain ⟨b, hb⟩ := hx
      exact ⟨a * b, by rw [ha, hb]; ring⟩
  have hm : geomSum (1 + x) p ≡ p [MOD p ^ 2] :=
    (geom_linear x p p hx).trans (by
      simpa using (Nat.ModEq.refl p).add (Nat.modEq_zero_iff_dvd.mpr hd))
  have hlt : p < p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hrem : geomSum (1 + x) p % p ^ 2 = p := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hm
  let d := geomSum (1 + x) p / p ^ 2
  refine ⟨p * d + 1, ?_, (Nat.coprime_mul_left_add_left 1 p d).2 (by simp)⟩
  calc
    geomSum (1 + x) p = p ^ 2 * d + geomSum (1 + x) p % p ^ 2 :=
      (Nat.div_add_mod (geomSum (1 + x) p) (p ^ 2)).symm
    _ = p ^ 2 * d + p := congrArg (fun r => p ^ 2 * d + r) hrem
    _ = _ := by ring

private lemma pow_one_add (x j : ℕ) : ∃ c : ℕ, (1 + x) ^ j = 1 + x * c := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1 + x * c, by rw [pow_succ, hc]; ring⟩

private lemma geom_prime_pow {p x : ℕ} (hp : Nat.Prime p)
    (hx : p ∣ x) (hx₂ : p = 2 → 4 ∣ x) (n : ℕ) :
    ∃ t : ℕ, geomSum (1 + x) (p ^ n) = p ^ n * t ∧ Nat.Coprime t p := by
  induction n with
  | zero => exact ⟨1, by simp [geomSum], by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, htp⟩ := ih
    obtain ⟨c, hc⟩ := pow_one_add x (p ^ n)
    obtain ⟨v, hv, hvp⟩ := geom_prime hp (dvd_mul_of_dvd_left hx c)
      (fun h => dvd_mul_of_dvd_left (hx₂ h) c)
    refine ⟨t * v, ?_, htp.mul_left hvp⟩
    rw [pow_succ, geom_mul, ht, hc, hv]
    ring

private lemma lte (p e n u : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e)
    (he₂ : p = 2 → 2 ≤ e) :
    ∃ t : ℕ, geomSum (1 + u * p ^ e) (p ^ n) = p ^ n * t ∧ Nat.Coprime t p := by
  apply geom_prime_pow hp
  · exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) u
  · intro h
    subst p
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (he₂ rfl)) u

private def normHom {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) : G →* G where
  toFun := normOp σ m
  map_one' := by
    induction m with
    | zero => rfl
    | succ m ih => simp [normOp, ih]
  map_mul' x y := by
    induction m with
    | zero => simp [normOp]
    | succ m ih =>
      simp only [normOp, ih, map_mul]
      ac_rfl

private lemma map_iter {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (σ : G →* G) (τ : H →* H)
    (hf : ∀ x, f (σ x) = τ (f x)) (m : ℕ) (x : G) :
    f (iterHom σ m x) = iterHom τ m (f x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterHom, MonoidHom.comp_apply, hf, ih]

private lemma map_norm {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (σ : G →* G) (τ : H →* H)
    (hf : ∀ x, f (σ x) = τ (f x)) (m : ℕ) (x : G) :
    f (normOp σ m x) = normOp τ m (f x) := by
  induction m with
  | zero => simp [normOp]
  | succ m ih => simp only [normOp, map_mul, ih, map_iter f σ τ hf]

private lemma norm_shift {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x : G) :
    σ (normOp σ m x) = normOp σ m x * iterHom σ m x * x⁻¹ := by
  induction m with
  | zero => simp [normOp, iterHom]
  | succ m ih =>
    simp only [normOp, map_mul, ih, iterHom, MonoidHom.comp_apply]
    ac_rfl

private lemma norm_coboundary {G : Type*} [CommGroup G] (σ : G →* G)
    (m : ℕ) (x : G) :
    normOp σ m (σ x * x⁻¹) = iterHom σ m x * x⁻¹ := by
  change normHom σ m (σ x * x⁻¹) = _
  rw [map_mul, map_inv]
  change normOp σ m (σ x) * (normOp σ m x)⁻¹ = _
  rw [← map_norm σ σ σ (fun _ => rfl), norm_shift]
  simp [mul_comm, mul_left_comm]

private lemma norm_of_power {G : Type*} [CommGroup G] (σ : G →* G)
    (z : G) (q : ℕ) (hz : σ z = z ^ q) (m : ℕ) :
    normOp σ m z = z ^ geomSum q m := by
  have hi (j : ℕ) : iterHom σ j z = z ^ (q ^ j) := by
    induction j with
    | zero => simp [iterHom]
    | succ j ih =>
      simp only [iterHom, MonoidHom.comp_apply, ih, map_pow, hz, ← pow_mul, pow_succ']
  induction m with
  | zero => simp [normOp, geomSum]
  | succ m ih => rw [normOp, geomSum, hi, ih, pow_add]

private lemma norm_fixed {G : Type*} [CommGroup G] (σ : G →* G)
    (a : G) (ha : σ a = a) (m : ℕ) :
    normOp σ m a = a ^ m := by
  calc
    normOp σ m a = a ^ geomSum 1 m := norm_of_power σ a 1 (by simpa using ha) m
    _ = a ^ m := by
      congr 1
      induction m with
      | zero => rfl
      | succ m ih => simp [geomSum, ih]

private lemma pow_preimage {G : Type*} [CommGroup G] {a : G} {d s : ℕ}
    (hd : Nat.Coprime d s) (hs : 1 ≤ s) (ha : a ^ s = 1) (r : ℕ) :
    ∃ m : ℕ, a ^ (d * m) = a ^ r := by
  let _ : NeZero s := ⟨by omega⟩
  let v := ZMod.unitOfCoprime d hd
  let z : ZMod s := ↑v⁻¹ * (r : ZMod s)
  refine ⟨z.val, pow_eq_pow_of_modEq ?_ ha⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hd]
  change (v : ZMod s) * (↑v⁻¹ * (r : ZMod s)) = _
  rw [← mul_assoc, Units.mul_inv, one_mul]

private lemma norm_root {G : Type*} [CommGroup G] (σ : G →* G)
    (p e n u : ℕ) (ζ : G) (hp : Nat.Prime p) (he : 1 ≤ e)
    (he₂ : p = 2 → 2 ≤ e) (hζ : ζ ^ (p ^ (e + n)) = 1)
    (hσ : σ ζ = ζ ^ (1 + u * p ^ e)) (r : ℕ) :
    ∃ m : ℕ, normOp σ (p ^ n) (ζ ^ m) = (ζ ^ (p ^ n)) ^ r := by
  obtain ⟨t, ht, htp⟩ := lte p e n u hp he he₂
  have htors : (ζ ^ (p ^ n)) ^ (p ^ e) = 1 := by
    rw [← pow_mul, ← pow_add, Nat.add_comm n e, hζ]
  obtain ⟨m, hm⟩ := pow_preimage (htp.pow_right e)
    (Nat.succ_le_of_lt (pow_pos hp.pos _)) htors r
  refine ⟨m, ?_⟩
  change normHom σ (p ^ n) (ζ ^ m) = _
  rw [map_pow]
  change (normOp σ (p ^ n) ζ) ^ m = _
  rw [norm_of_power σ ζ _ hσ, ht, pow_mul ζ, ← pow_mul (ζ ^ (p ^ n)), hm]

private lemma norm_split {G : Type*} [CommGroup G] (σ : G →* G)
    (p e n u s : ℕ) (ζ a : G) (hp : Nat.Prime p) (he : 1 ≤ e)
    (he₂ : p = 2 → 2 ≤ e) (hps : Nat.Coprime p s) (hs : 1 ≤ s)
    (hζ : ζ ^ (p ^ (e + n)) = 1) (hσ : σ ζ = ζ ^ (1 + u * p ^ e))
    (hfix : σ a = a) (ha : a ^ (s * p ^ e) = 1)
    (hroot : ∀ k : ℕ, (a * (a ^ k)⁻¹) ^ (p ^ e) = 1 →
      ∃ r : ℕ, a * (a ^ k)⁻¹ = (ζ ^ (p ^ n)) ^ r) :
    ∃ m₁ m₂ : ℕ, normOp σ (p ^ n) (a ^ (p ^ e * m₁) * ζ ^ m₂) = a := by
  have hsa : (a ^ (p ^ e)) ^ s = 1 := by
    rw [← pow_mul, Nat.mul_comm _ s, ha]
  obtain ⟨m₁, hm₁⟩ := pow_preimage (hps.pow_left (e + n)) hs hsa 1
  let k := p ^ e * m₁ * p ^ n
  have hk : (a ^ k) ^ (p ^ e) = a ^ (p ^ e) := by
    calc
      _ = (a ^ (p ^ e)) ^ (p ^ (e + n) * m₁) := by
        rw [← pow_mul, ← pow_mul, pow_add]
        congr 1
        dsimp only [k]
        ac_rfl
      _ = _ := by simpa using hm₁
  obtain ⟨r, hr⟩ := hroot k (by rw [mul_pow, inv_pow, hk, mul_inv_cancel])
  obtain ⟨m₂, hm₂⟩ := norm_root σ p e n u ζ hp he he₂ hζ hσ r
  refine ⟨m₁, m₂, ?_⟩
  change normHom σ (p ^ n) (a ^ (p ^ e * m₁) * ζ ^ m₂) = _
  rw [map_mul]
  change normOp σ (p ^ n) (a ^ (p ^ e * m₁)) * normOp σ (p ^ n) (ζ ^ m₂) = _
  have hfix' : σ (a ^ (p ^ e * m₁)) = a ^ (p ^ e * m₁) := by rw [map_pow, hfix]
  rw [norm_fixed σ _ hfix', ← pow_mul, hm₂, ← hr]
  change a ^ k * (a * (a ^ k)⁻¹) = a
  rw [mul_left_comm, mul_inv_cancel, mul_one]

private theorem part1 : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p e n u hp he he₂ _
    exact lte p e n u hp he he₂
  · intro G _ σ p e n u ζ hp he he₂ _ hζ hσ r
    exact norm_root σ p e n u ζ hp he he₂ hζ hσ r
  · intro G _ σ p n s a hc hs hfix ha
    obtain ⟨m, hm⟩ := pow_preimage (hc.pow_left n) hs ha 1
    refine ⟨m, ?_⟩
    have hfix' : σ (a ^ m) = a ^ m := by rw [map_pow, hfix]
    rw [norm_fixed σ _ hfix', ← pow_mul, Nat.mul_comm m]
    simpa using hm
  · intro G _ σ p e n u s ζ a hp he he₂ _ hc hs hζ hσ hfix ha hroot
    apply norm_split σ p e n u s ζ a hp he he₂ hc hs hζ hσ hfix ha
    intro k hk
    exact hroot _ (by simp [map_mul, map_inv, map_pow, hfix]) hk

private lemma conjugation {G : Type*} [CommGroup G] {σ J : G →* G}
    (hJ : ∀ x, J (J x) = x) (hcomm : ∀ x, J (σ x) = σ (J x)) (x : G) :
    J (σ (J x)) = σ x := by rw [hcomm, hJ]

private theorem part2 : Part2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ σ J hJ hcomm x
    exact conjugation hJ hcomm x
  · intro G _ σ J hJ hcomm hanti x
    simpa only [conjugation hJ hcomm] using hanti x
  · intro G _ σ J p n x hp hp₂ _ hJ hcomm hiter hne hanti
    have hσ₂ (y : G) : σ (σ y) = y := by
      simpa only [conjugation hJ hcomm] using hanti y
    have hi (k : ℕ) : iterHom σ (2 * k + 1) x = σ x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
        change σ (σ (iterHom σ (2 * k + 1) x)) = σ x
        rw [hσ₂, ih]
    obtain ⟨k, hk⟩ := odd_iff_exists_bit1.mp (show Odd (p ^ n) from (hp.odd_of_ne_two hp₂).pow)
    exact hne ((hi k).symm.trans (hk ▸ hiter x))

private def cobHom {G : Type*} [CommGroup G] (σ : G →* G) : G →* G where
  toFun x := σ x * x⁻¹
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, mul_inv_rev]
    ac_rfl

private lemma map_cob {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (σ : G →* G) (τ : H →* H)
    (hf : ∀ x, f (σ x) = τ (f x)) (x : G) :
    f (cobHom σ x) = cobHom τ (f x) := by
  change f (σ x * x⁻¹) = τ (f x) * (f x)⁻¹
  rw [map_mul, map_inv, hf]

private theorem part3 : Part3 := by
  intro K I _ _ pr σK JK σI JI p e n u s ζ hp he he₂ _ hc hs
    hiterK hJK hJKσ hiterI _ hJIσ hprσ hprJ hζpr hζ hσ htors hroot h90 a α hα
  let β := α * (JK α)⁻¹
  let b := a * (JI a)⁻¹
  let m := p ^ n
  let y := normOp σK m β
  have hb : σI b * b⁻¹ = pr β := by
    change cobHom σI (a * (JI a)⁻¹) = pr (α * (JK α)⁻¹)
    rw [map_mul, map_inv, ← map_cob JI σI σI hJIσ, map_mul, map_inv, hprJ]
    change (σI a * a⁻¹) * (JI (σI a * a⁻¹))⁻¹ = _
    rw [hα]
  have hypr : pr y = 1 := by
    dsimp only [y]
    rw [map_norm pr σK σI hprσ, ← hb, norm_coboundary, hiterI, mul_inv_cancel]
  have hyfix : σK y = y := by
    dsimp only [y]
    rw [norm_shift, hiterK, mul_assoc, mul_inv_cancel, mul_one]
  have hyJ : y * JK y = 1 := by
    have hβJ : JK β = β⁻¹ := by simp [β, hJK, mul_inv_rev]
    dsimp only [y]
    rw [map_norm JK σK σK hJKσ, hβJ]
    change normHom σK m β * normHom σK m β⁻¹ = 1
    simp
  refine ⟨hb, hypr, hyfix, hyJ, ?_⟩
  obtain ⟨m₁, m₂, hw⟩ := norm_split σK p e n u s ζ y hp he he₂ hc hs hζ hσ
    hyfix (htors y hypr hyfix hyJ) (fun k hk =>
      hroot _ (by simp [hypr]) (by simp [hyfix]) hk)
  let w := y ^ (p ^ e * m₁) * ζ ^ m₂
  have hwpr : pr w = 1 := by simp [w, hypr, hζpr]
  have hunit : normOp σK m (β * w⁻¹) = 1 := by
    change normHom σK m (β * w⁻¹) = 1
    rw [map_mul, map_inv]
    change normOp σK m β * (normOp σK m w)⁻¹ = 1
    rw [show normOp σK m w = y from hw]
    exact mul_inv_cancel y
  obtain ⟨γ, hγ⟩ := h90 (β * w⁻¹) hunit
  have hβ : β = w * (σK γ * γ⁻¹) := by
    rw [← hγ, mul_comm w, mul_assoc, inv_mul_cancel, mul_one]
  have hbg : σI b * b⁻¹ = σI (pr γ) * (pr γ)⁻¹ := by
    rw [hb, hβ, map_mul, hwpr, one_mul, map_mul, map_inv, hprσ]
  refine ⟨w, γ, hwpr, hw, hβ, hbg, mul_inv_eq_one.mp ?_⟩
  change cobHom σI (b * (pr γ)⁻¹) = 1
  rw [map_mul, map_inv]
  change (σI b * b⁻¹) * (σI (pr γ) * (pr γ)⁻¹)⁻¹ = 1
  rw [hbg, mul_inv_cancel]

private theorem part4 : Part4 := by
  constructor
  · intro K I _ _ pr σI JI a α δ hα hδ
    have hb : a * (JI a)⁻¹ = a ^ 2 * (pr δ)⁻¹ := by
      apply eq_mul_inv_iff_mul_eq.mpr
      rw [← hδ, pow_two]
      calc
        _ = (a * a) * ((JI a)⁻¹ * JI a) := by ac_rfl
        _ = _ := by simp
    change cobHom σI (a * (JI a)⁻¹) = _
    rw [hb, map_mul, map_pow, map_inv]
    change (σI a * a⁻¹) ^ 2 * (σI (pr δ) * (pr δ)⁻¹)⁻¹ = _
    rw [hα, mul_inv_rev, inv_inv]
  · intro K I _ _ pr JK σI JI a α δ hcomm hprJ hα hδ
    have hd : cobHom σI (pr δ) = pr (α * JK α) := by
      rw [← hδ, map_mul, ← map_cob JI σI σI hcomm, map_mul, hprJ]
      change (σI a * a⁻¹) * JI (σI a * a⁻¹) = _
      rw [hα]
    refine ⟨hd, ?_⟩
    have hinv : pr δ * (σI (pr δ))⁻¹ = (cobHom σI (pr δ))⁻¹ := by
      change _ = (σI (pr δ) * (pr δ)⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv]
    rw [hinv, hd, map_mul, map_mul, map_inv, mul_inv_rev, pow_two]
    calc
      _ = (pr α * (pr α)⁻¹) * (pr α * (pr (JK α))⁻¹) := by ac_rfl
      _ = _ := by simp

end OMA.S_mo_304077.Proof

theorem OMA.solution : type_of% @OMA.S_mo_304077.main :=
  ⟨OMA.S_mo_304077.Proof.part1, OMA.S_mo_304077.Proof.part2,
    OMA.S_mo_304077.Proof.part3, OMA.S_mo_304077.Proof.part4⟩
